#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

using Mask = std::uint16_t;

namespace {

constexpr int N = 12;
constexpr Mask CARRIER = (Mask{1} << 6) - 1;

int pc(Mask mask) { return std::popcount(mask); }

bool forbidden_local_row(int d3, int d4, int d5, int d6) {
  const std::array<int, 4> row{d3, d4, d5, d6};
  return row == std::array<int, 4>{8, 9, 0, 2} ||
         row == std::array<int, 4>{9, 6, 3, 1} ||
         row == std::array<int, 4>{10, 3, 6, 0} ||
         row == std::array<int, 4>{11, 4, 2, 2} ||
         // Dumnicki--Farnik--Glowka--Lampa-Baczynska--Malara--
         // Szemberg--Szpond--Tutaj-Gasinska: eleven projective lines
         // cannot have seventeen triple points (over any field).
         row == std::array<int, 4>{4, 17, 0, 0};
}

std::vector<int> allowed_d4(int d5, int d6) {
  std::vector<int> result;
  for (int d4 = 0; d4 < 30; ++d4) {
    const int d3 = 55 - 3 * d4 - 6 * d5 - 10 * d6;
    if (d3 < 0) continue;
    const int melchior_defect = d3 - d5 - 2 * d6 - 3;
    if (melchior_defect < 0) continue;
    if (2 * d3 + 3 * d4 + 4 * d5 + 5 * d6 < 52) continue;
    if (melchior_defect == 0 &&
        !(d3 == 7 && d4 == 8 && d5 == 4 && d6 == 0)) {
      continue;
    }
    if (forbidden_local_row(d3, d4, d5, d6)) continue;
    result.push_back(d4);
  }
  return result;
}

struct Graph {
  std::vector<Mask> blocks;
  std::vector<std::vector<std::uint64_t>> adjacent;

  bool edge(int left, int right) const {
    return (adjacent[left][right >> 6] >> (right & 63)) & 1ULL;
  }

  void build(int maximum_intersection) {
    const int count = static_cast<int>(blocks.size());
    const int words = (count + 63) / 64;
    adjacent.assign(count, std::vector<std::uint64_t>(words));
    for (int left = 0; left < count; ++left) {
      for (int right = left + 1; right < count; ++right) {
        if (pc(blocks[left] & blocks[right]) <= maximum_intersection) {
          adjacent[left][right >> 6] |= 1ULL << (right & 63);
          adjacent[right][left >> 6] |= 1ULL << (left & 63);
        }
      }
    }
  }

  void color_bound(const std::vector<int> &vertices, std::vector<int> &order,
                   std::vector<int> &bounds) const {
    std::vector<std::vector<int>> classes;
    for (int vertex : vertices) {
      int color = 0;
      for (; color < static_cast<int>(classes.size()); ++color) {
        bool independent = true;
        for (int other : classes[color]) {
          if (edge(vertex, other)) {
            independent = false;
            break;
          }
        }
        if (independent) break;
      }
      if (color == static_cast<int>(classes.size())) classes.emplace_back();
      classes[color].push_back(vertex);
    }
    order.clear();
    bounds.clear();
    for (int color = 0; color < static_cast<int>(classes.size()); ++color) {
      for (int vertex : classes[color]) {
        order.push_back(vertex);
        bounds.push_back(color + 1);
      }
    }
  }
};

struct CliqueResult {
  int size = 0;
  std::uint64_t nodes = 0;
  std::vector<Mask> witness;
};

CliqueResult maximum_line_clique(const std::vector<Mask> &blocks) {
  Graph graph;
  graph.blocks = blocks;
  graph.build(1);
  int best = 0;
  std::uint64_t nodes = 0;
  std::vector<int> current, best_indices;
  auto recurse = [&](auto &&self, std::vector<int> candidates) -> void {
    ++nodes;
    if (candidates.empty()) {
      if (static_cast<int>(current.size()) > best) {
        best = static_cast<int>(current.size());
        best_indices = current;
      }
      return;
    }
    std::vector<int> order, bounds;
    graph.color_bound(candidates, order, bounds);
    std::unordered_set<int> active(candidates.begin(), candidates.end());
    for (int index = static_cast<int>(order.size()) - 1; index >= 0; --index) {
      if (static_cast<int>(current.size()) + bounds[index] <= best) return;
      const int vertex = order[index];
      if (!active.contains(vertex)) continue;
      std::vector<int> next;
      for (int other : active) {
        if (other != vertex && graph.edge(vertex, other)) next.push_back(other);
      }
      std::sort(next.begin(), next.end());
      current.push_back(vertex);
      self(self, std::move(next));
      current.pop_back();
      active.erase(vertex);
    }
  };
  std::vector<int> all(blocks.size());
  std::iota(all.begin(), all.end(), 0);
  recurse(recurse, std::move(all));
  CliqueResult result;
  result.size = best;
  result.nodes = nodes;
  for (int index : best_indices) result.witness.push_back(blocks[index]);
  return result;
}

struct CompletionEnumerator {
  int b5 = 0;
  int target4 = 0;
  int expected3 = 0;
  int system_id = 0;
  std::vector<Mask> five;
  Graph graph;
  std::array<std::vector<int>, N> allowed{};
  std::array<int, N> minimum{};
  std::array<int, N> maximum{};
  std::array<int, N> degree{};
  std::vector<int> chosen;
  std::uint64_t nodes = 0;
  std::uint64_t completions = 0;
  std::uint64_t line_nodes = 0;
  int maximum_line = 0;
  std::ostream *completion_output = nullptr;

  bool final_degrees_allowed() const {
    for (int point = 0; point < N; ++point) {
      if (!std::binary_search(allowed[point].begin(), allowed[point].end(),
                              degree[point])) {
        return false;
      }
    }
    return true;
  }

  void inspect() {
    if (!final_degrees_allowed()) return;
    ++completions;
    std::vector<Mask> blocks{CARRIER};
    blocks.insert(blocks.end(), five.begin(), five.end());
    for (int index : chosen) blocks.push_back(graph.blocks[index]);

    int triples = 0;
    for (int a = 0; a < N; ++a) {
      for (int b = a + 1; b < N; ++b) {
        for (int c = b + 1; c < N; ++c) {
          const Mask triple = (Mask{1} << a) | (Mask{1} << b) |
                              (Mask{1} << c);
          bool covered = false;
          for (Mask block : blocks) {
            if ((block & triple) == triple) {
              if (covered) std::abort();
              covered = true;
            }
          }
          if (!covered) {
            blocks.push_back(triple);
            ++triples;
          }
        }
      }
    }
    if (triples != expected3 || blocks.size() != 66) std::abort();

    const auto line = maximum_line_clique(blocks);
    line_nodes += line.nodes;
    if (line.size > maximum_line) {
      maximum_line = line.size;
      std::cout << "  system=" << system_id << " new_line_maximum="
                << maximum_line << " witness=";
      for (Mask block : line.witness) std::cout << block << ',';
      std::cout << '\n';
    }
    if (completion_output != nullptr) {
      *completion_output << system_id << ' ' << (completions - 1)
                         << ' ' << line.size;
      for (Mask block : blocks) *completion_output << ' ' << block;
      *completion_output << '\n';
    }
  }

  void recurse(std::vector<int> candidates) {
    ++nodes;
    const int need = target4 - static_cast<int>(chosen.size());
    if (need == 0) {
      inspect();
      return;
    }
    if (static_cast<int>(candidates.size()) < need) return;

    std::array<int, N> available{};
    for (int vertex : candidates) {
      for (int point = 0; point < N; ++point) {
        if ((graph.blocks[vertex] >> point) & 1U) ++available[point];
      }
    }
    int residual_capacity = 0;
    for (int point = 0; point < N; ++point) {
      if (degree[point] > maximum[point] ||
          degree[point] + available[point] < minimum[point]) {
        return;
      }
      residual_capacity += maximum[point] - degree[point];
    }
    if (residual_capacity < 4 * need) return;

    std::vector<int> order, bounds;
    graph.color_bound(candidates, order, bounds);
    std::unordered_set<int> active(candidates.begin(), candidates.end());
    for (int index = static_cast<int>(order.size()) - 1; index >= 0; --index) {
      if (static_cast<int>(chosen.size()) + bounds[index] < target4) return;
      const int vertex = order[index];
      if (!active.contains(vertex)) continue;
      const Mask block = graph.blocks[vertex];
      bool fits = true;
      for (int point = 0; point < N; ++point) {
        if (((block >> point) & 1U) && degree[point] >= maximum[point]) {
          fits = false;
          break;
        }
      }
      if (fits) {
        for (int point = 0; point < N; ++point) {
          if ((block >> point) & 1U) ++degree[point];
        }
        chosen.push_back(vertex);
        std::vector<int> next;
        for (int other : active) {
          if (other != vertex && graph.edge(vertex, other)) next.push_back(other);
        }
        std::sort(next.begin(), next.end());
        recurse(std::move(next));
        chosen.pop_back();
        for (int point = 0; point < N; ++point) {
          if ((block >> point) & 1U) --degree[point];
        }
      }
      active.erase(vertex);
    }
  }

  void run() {
    target4 = 45 - 3 * b5;
    expected3 = 20 + 2 * b5;
    std::array<int, N> degree5{};
    for (Mask block : five) {
      if (pc(block) != 5 || pc(block & CARRIER) > 2) std::abort();
      for (int point = 0; point < N; ++point) {
        if ((block >> point) & 1U) ++degree5[point];
      }
    }
    for (int point = 0; point < N; ++point) {
      allowed[point] = allowed_d4(degree5[point], point < 6 ? 1 : 0);
      if (allowed[point].empty()) std::abort();
      minimum[point] = allowed[point].front();
      maximum[point] = allowed[point].back();
    }
    for (int a = 0; a < N; ++a) {
      for (int b = a + 1; b < N; ++b) {
        for (int c = b + 1; c < N; ++c) {
          for (int d = c + 1; d < N; ++d) {
            const Mask block = (Mask{1} << a) | (Mask{1} << b) |
                               (Mask{1} << c) | (Mask{1} << d);
            if (pc(block & CARRIER) > 2) continue;
            bool compatible = true;
            for (Mask other : five) {
              if (pc(block & other) > 2) {
                compatible = false;
                break;
              }
            }
            if (compatible) graph.blocks.push_back(block);
          }
        }
      }
    }
    graph.build(2);
    std::vector<int> all(graph.blocks.size());
    std::iota(all.begin(), all.end(), 0);
    recurse(std::move(all));
  }
};

}  // namespace

int main(int argc, char **argv) {
  if (argc != 3 && argc != 4) {
    std::cerr << "usage: verify_n12_B66_exact_completions B5 SURVIVORS "
                 "[COMPLETIONS]\n";
    return 2;
  }
  const int b5 = std::stoi(argv[1]);
  if (b5 != 6 && b5 != 8) return 2;
  std::ifstream input(argv[2]);
  if (!input) return 2;
  std::ofstream completion_output;
  if (argc == 4) {
    completion_output.open(argv[3]);
    if (!completion_output) return 2;
  }

  int systems = 0;
  std::uint64_t total_completions = 0;
  std::uint64_t total_four_nodes = 0;
  std::uint64_t total_line_nodes = 0;
  int global_maximum = 0;
  while (true) {
    std::vector<Mask> five(b5);
    for (Mask &block : five) input >> block;
    if (!input) {
      if (input.eof()) break;
      return 2;
    }
    CompletionEnumerator enumerator;
    enumerator.b5 = b5;
    enumerator.system_id = systems;
    enumerator.five = std::move(five);
    enumerator.completion_output = argc == 4 ? &completion_output : nullptr;
    enumerator.run();
    std::cout << "system=" << systems
              << " four_candidates=" << enumerator.graph.blocks.size()
              << " four_nodes=" << enumerator.nodes
              << " completions=" << enumerator.completions
              << " maximum_line_clique=" << enumerator.maximum_line
              << " line_nodes=" << enumerator.line_nodes << '\n';
    total_completions += enumerator.completions;
    total_four_nodes += enumerator.nodes;
    total_line_nodes += enumerator.line_nodes;
    global_maximum = std::max(global_maximum, enumerator.maximum_line);
    ++systems;
  }
  std::cout << "b5=" << b5 << " systems=" << systems
            << " completions=" << total_completions
            << " four_nodes=" << total_four_nodes
            << " global_maximum_line_clique=" << global_maximum
            << " line_nodes=" << total_line_nodes << '\n';
  if (systems == 0 || total_completions == 0) {
    std::cerr << "expected incidence survivors\n";
    return 1;
  }
  if (global_maximum >= 16) {
    std::cerr << "a required-size line layer survives\n";
    return 1;
  }
  std::cout << "Erdos506 n=12 B=66 b5=" << b5
            << " exact-completion line terminal: PASSED\n";
}

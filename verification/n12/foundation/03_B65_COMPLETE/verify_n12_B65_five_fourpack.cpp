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
using Perm = std::array<std::uint8_t, N>;

int pc(Mask mask) { return std::popcount(mask); }

Mask image(Mask mask, const Perm &permutation) {
  Mask result = 0;
  for (int point = 0; point < N; ++point) {
    if ((mask >> point) & 1U) result |= Mask{1} << permutation[point];
  }
  return result;
}

int local_cap4(int degree5, int degree6) {
  int maximum = -1;
  for (int degree4 = 0; degree4 < 30; ++degree4) {
    const int degree3 = 55 - 3 * degree4 - 6 * degree5 - 10 * degree6;
    if (degree3 < 0) continue;
    const int sigma = degree3 - degree5 - 2 * degree6 - 3;
    if (sigma < 0) continue;
    if (2 * degree3 + 3 * degree4 + 4 * degree5 + 5 * degree6 < 52) {
      continue;
    }
    if (sigma == 0 &&
        !(degree3 == 7 && degree4 == 8 && degree5 == 4 && degree6 == 0)) {
      continue;
    }
    const std::array<int, 4> row{degree3, degree4, degree5, degree6};
    if (row == std::array<int, 4>{8, 9, 0, 2} ||
        row == std::array<int, 4>{9, 6, 3, 1} ||
        row == std::array<int, 4>{10, 3, 6, 0} ||
        row == std::array<int, 4>{11, 4, 2, 2}) {
      continue;
    }
    maximum = degree4;
  }
  return maximum;
}

struct FourSolver {
  int target = 0;
  std::vector<Mask> blocks;
  std::vector<std::vector<std::uint64_t>> adjacent;
  std::array<int, N> cap{};
  std::array<int, N> lower{};
  std::uint64_t nodes = 0;

  bool edge(int left, int right) const {
    return (adjacent[left][right >> 6] >> (right & 63)) & 1ULL;
  }

  void build_graph() {
    const int count = static_cast<int>(blocks.size());
    const int words = (count + 63) / 64;
    adjacent.assign(count, std::vector<std::uint64_t>(words));
    for (int left = 0; left < count; ++left) {
      for (int right = left + 1; right < count; ++right) {
        if (pc(blocks[left] & blocks[right]) <= 2) {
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

  bool recurse(std::vector<int> candidates, int chosen,
               std::array<int, N> degree) {
    ++nodes;
    const int need = target - chosen;
    if (need == 0) {
      for (int point = 0; point < N; ++point) {
        if (degree[point] < lower[point] || degree[point] > cap[point]) {
          return false;
        }
      }
      return true;
    }
    if (static_cast<int>(candidates.size()) < need) return false;

    std::array<int, N> available{};
    for (int vertex : candidates) {
      for (int point = 0; point < N; ++point) {
        if ((blocks[vertex] >> point) & 1U) ++available[point];
      }
    }
    int residual_capacity = 0;
    for (int point = 0; point < N; ++point) {
      if (degree[point] > cap[point] ||
          degree[point] + available[point] < lower[point]) {
        return false;
      }
      residual_capacity += cap[point] - degree[point];
    }
    if (residual_capacity < 4 * need) return false;

    std::vector<int> order, bounds;
    color_bound(candidates, order, bounds);
    std::unordered_set<int> active(candidates.begin(), candidates.end());
    for (int index = static_cast<int>(order.size()) - 1; index >= 0; --index) {
      if (chosen + bounds[index] < target) return false;
      const int vertex = order[index];
      if (!active.contains(vertex)) continue;
      const Mask block = blocks[vertex];
      bool fits = true;
      auto next_degree = degree;
      for (int point = 0; point < N; ++point) {
        if ((block >> point) & 1U) {
          if (next_degree[point] >= cap[point]) fits = false;
          ++next_degree[point];
        }
      }
      if (fits) {
        std::vector<int> next;
        for (int other : active) {
          if (other == vertex || !edge(vertex, other)) continue;
          bool possible = true;
          for (int point = 0; point < N; ++point) {
            if (((blocks[other] >> point) & 1U) &&
                next_degree[point] >= cap[point]) {
              possible = false;
              break;
            }
          }
          if (possible) next.push_back(other);
        }
        std::sort(next.begin(), next.end());
        if (recurse(std::move(next), chosen + 1, next_degree)) return true;
      }
      active.erase(vertex);
    }
    return false;
  }

  bool solve() {
    build_graph();
    std::vector<int> all(blocks.size());
    std::iota(all.begin(), all.end(), 0);
    return recurse(std::move(all), 0, {});
  }
};

struct Enumerator {
  int five_count = 0;
  int intersection = 0;
  int four_count = 0;
  Mask carrier1 = 0;
  Mask carrier2 = 0;
  std::array<int, N> degree5{};
  std::array<int, N> degree6{};
  std::vector<Mask> five_candidates;
  std::vector<Mask> selected;
  std::vector<Perm> root_group;
  std::ofstream *survivors = nullptr;
  bool stop_after_first = false;
  bool stopped = false;
  std::uint64_t five_nodes = 0;
  std::uint64_t five_systems = 0;
  std::uint64_t local_feasible = 0;
  std::uint64_t four_sat = 0;
  std::uint64_t four_nodes = 0;

  Enumerator(int count, int meet) : five_count(count), intersection(meet) {
    four_count = 39 - 3 * five_count;
    for (int point = 0; point < 6; ++point) carrier1 |= Mask{1} << point;
    for (int point = 0; point < intersection; ++point) {
      carrier2 |= Mask{1} << point;
    }
    for (int point = 6; point < 12 - intersection; ++point) {
      carrier2 |= Mask{1} << point;
    }
    for (int point = 0; point < N; ++point) {
      degree6[point] = ((carrier1 >> point) & 1U) + ((carrier2 >> point) & 1U);
    }
    for (Mask mask = 0; mask < (Mask{1} << N); ++mask) {
      if (pc(mask) == 5 && pc(mask & carrier1) <= 2 &&
          pc(mask & carrier2) <= 2) {
        five_candidates.push_back(mask);
      }
    }
    selected.reserve(five_count);
  }

  void build_group() {
    std::vector<std::vector<int>> groups(4);
    for (int point = 0; point < N; ++point) {
      const bool first = (carrier1 >> point) & 1U;
      const bool second = (carrier2 >> point) & 1U;
      groups[2 * first + second].push_back(point);
    }
    Perm current{};
    std::iota(current.begin(), current.end(), 0);
    auto recurse_groups = [&](auto &&self, int group_index) -> void {
      if (group_index == static_cast<int>(groups.size())) {
        root_group.push_back(current);
        return;
      }
      auto image_group = groups[group_index];
      do {
        for (int index = 0; index < static_cast<int>(groups[group_index].size());
             ++index) {
          current[groups[group_index][index]] = image_group[index];
        }
        self(self, group_index + 1);
      } while (std::next_permutation(image_group.begin(), image_group.end()));
    };
    recurse_groups(recurse_groups, 0);
  }

  bool compatible(Mask mask) const {
    for (Mask block : selected) {
      if (pc(mask & block) > 2) return false;
    }
    for (int point = 0; point < N; ++point) {
      if ((mask >> point) & 1U &&
          degree5[point] >= (degree6[point] == 0 ? 7 :
                             degree6[point] == 1 ? 5 : 3)) {
        return false;
      }
    }
    return true;
  }

  void test_leaf() {
    ++five_systems;
    FourSolver solver;
    solver.target = four_count;
    int cap_sum = 0;
    for (int point = 0; point < N; ++point) {
      solver.cap[point] = local_cap4(degree5[point], degree6[point]);
      if (solver.cap[point] < 0) return;
      cap_sum += solver.cap[point];
    }
    const int slack = cap_sum - 4 * four_count;
    if (slack < 0) return;
    ++local_feasible;
    for (int point = 0; point < N; ++point) {
      solver.lower[point] = std::max(0, solver.cap[point] - slack);
    }
    for (Mask mask = 0; mask < (Mask{1} << N); ++mask) {
      if (pc(mask) != 4 || pc(mask & carrier1) > 2 ||
          pc(mask & carrier2) > 2) {
        continue;
      }
      bool good = true;
      for (Mask five : selected) {
        if (pc(mask & five) > 2) {
          good = false;
          break;
        }
      }
      if (good) solver.blocks.push_back(mask);
    }
    const bool feasible = solver.solve();
    four_nodes += solver.nodes;
    if (!feasible) return;
    ++four_sat;
    if (survivors != nullptr) {
      *survivors << intersection;
      for (Mask block : selected) *survivors << ' ' << block;
      *survivors << '\n';
    }
    if (stop_after_first) stopped = true;
  }

  void recurse(Mask lower, const std::vector<Perm> &group) {
    if (stopped) return;
    ++five_nodes;
    if (static_cast<int>(selected.size()) == five_count) {
      test_leaf();
      return;
    }
    const int need = five_count - static_cast<int>(selected.size());
    auto iterator = std::lower_bound(five_candidates.begin(), five_candidates.end(), lower);
    if (std::distance(iterator, five_candidates.end()) < need) return;
    for (; iterator != five_candidates.end(); ++iterator) {
      const Mask mask = *iterator;
      if (!compatible(mask)) continue;
      Mask orbit_minimum = mask;
      for (const Perm &permutation : group) {
        const Mask candidate = image(mask, permutation);
        if (candidate >= lower && candidate < orbit_minimum) orbit_minimum = candidate;
      }
      if (orbit_minimum != mask) continue;
      selected.push_back(mask);
      for (int point = 0; point < N; ++point) {
        if ((mask >> point) & 1U) ++degree5[point];
      }
      std::vector<Perm> stabilizer;
      stabilizer.reserve(group.size());
      for (const Perm &permutation : group) {
        if (image(mask, permutation) == mask) stabilizer.push_back(permutation);
      }
      recurse(mask + 1, stabilizer);
      for (int point = 0; point < N; ++point) {
        if ((mask >> point) & 1U) --degree5[point];
      }
      selected.pop_back();
      if (stopped) return;
    }
  }

  void run() {
    if (five_count == 0) {
      test_leaf();
    } else if (!five_candidates.empty()) {
      build_group();
      recurse(0, root_group);
    }
  }
};

}  // namespace

int main(int argc, char **argv) {
  if (argc < 3 || argc > 5) {
    std::cerr << "usage: verify_n12_B65_five_fourpack B5 INTERSECTION "
                 "[SURVIVORS] [--first]\n";
    return 2;
  }
  const int five_count = std::stoi(argv[1]);
  const int intersection = std::stoi(argv[2]);
  if (five_count < 0 || five_count > 12 || intersection < 0 || intersection > 2) {
    return 2;
  }
  Enumerator enumerator(five_count, intersection);
  std::ofstream output;
  if (argc >= 4 && std::string(argv[3]) != "--first") {
    output.open(argv[3]);
    if (!output) return 2;
    enumerator.survivors = &output;
  }
  if ((argc >= 4 && std::string(argv[3]) == "--first") ||
      (argc == 5 && std::string(argv[4]) == "--first")) {
    enumerator.stop_after_first = true;
  }
  enumerator.run();
  std::cout << "b5=" << five_count << " t=" << intersection
            << " five_candidates=" << enumerator.five_candidates.size()
            << " group=" << enumerator.root_group.size()
            << " five_nodes=" << enumerator.five_nodes
            << " five_systems=" << enumerator.five_systems
            << " local_feasible=" << enumerator.local_feasible
            << " fourpack_SAT=" << enumerator.four_sat
            << " four_nodes=" << enumerator.four_nodes;
  if (enumerator.stopped) std::cout << " STOPPED_AFTER_FIRST";
  std::cout << '\n';
}

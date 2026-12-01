#ifndef ERDOS506_B81_INPUT_CHECKS_HPP
#define ERDOS506_B81_INPUT_CHECKS_HPP

// Operational validation only. The original search implementation is unchanged.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace erdos506_audit {
inline long long integer(const std::string& token) {
    std::size_t consumed = 0;
    long long value;
    try { value = std::stoll(token, &consumed, 10); }
    catch (const std::exception&) { throw std::runtime_error("invalid integer: " + token); }
    if (consumed != token.size()) throw std::runtime_error("invalid integer: " + token);
    return value;
}

inline std::vector<std::vector<long long>> rows(const std::string& path,
                                               std::size_t width) {
    std::ifstream stream(path);
    if (!stream.is_open()) throw std::runtime_error("cannot open input: " + path);
    std::vector<std::vector<long long>> answer;
    std::string line;
    std::size_t number = 0;
    while (std::getline(stream, line)) {
        ++number;
        std::istringstream input(line);
        std::string token;
        std::vector<long long> values;
        while (input >> token) values.push_back(integer(token));
        if (values.empty()) continue;
        if (values.size() != width)
            throw std::runtime_error("wrong field count in " + path + ":" + std::to_string(number));
        answer.push_back(std::move(values));
    }
    if (stream.bad()) throw std::runtime_error("read failure: " + path);
    if (answer.empty()) throw std::runtime_error("empty input: " + path);
    return answer;
}

inline void allowed_table(const std::string& path) {
    const auto table = rows(path, 4);
    if (table.size() != 214) throw std::runtime_error("expected 214 allowed local rows");
    std::set<std::vector<long long>> seen;
    for (const auto& row : table) {
        if (!seen.insert(row).second) throw std::runtime_error("duplicate allowed local row");
        const auto d3 = row[0], d4 = row[1], d5 = row[2], d6 = row[3];
        if (d3 < 0 || d3 > 66 || d4 < 0 || d4 > 22 ||
            d5 < 0 || d5 > 11 || d6 < 0 || d6 > 6 ||
            d3 + 3*d4 + 6*d5 + 10*d6 != 66 ||
            d3 - d5 - 2*d6 < 3 ||
            2*d3 + 3*d4 + 4*d5 + 5*d6 < 60)
            throw std::runtime_error("invalid allowed local row");
    }
}

inline int popcount(unsigned value) { return __builtin_popcount(value); }

inline std::size_t five_families(const std::string& path, int count) {
    const auto families = rows(path, static_cast<std::size_t>(count));
    std::set<std::vector<long long>> seen;
    for (auto family : families) {
        std::sort(family.begin(), family.end());
        if (!seen.insert(family).second) throw std::runtime_error("duplicate five-block family");
        for (std::size_t i = 0; i < family.size(); ++i) {
            const auto block = family[i];
            if (block <= 0 || block >= 8192 || popcount(static_cast<unsigned>(block)) != 5)
                throw std::runtime_error("invalid five-block mask");
            if (popcount(static_cast<unsigned>(block) & 63U) > 2)
                throw std::runtime_error("five-block intersects fixed six-block in more than two points");
            for (std::size_t j = 0; j < i; ++j)
                if (popcount(static_cast<unsigned>(block & family[j])) > 2)
                    throw std::runtime_error("five-blocks intersect in more than two points");
        }
    }
    return families.size();
}

inline void writable_output(const std::string& path,
                            const std::string& local,
                            const std::string& families) {
    namespace fs = std::filesystem;
    const auto output = fs::weakly_canonical(path);
    if (fs::exists(path) && !fs::is_regular_file(path))
        throw std::runtime_error("output is not a regular file: " + path);
    if (output == fs::weakly_canonical(local) || output == fs::weakly_canonical(families))
        throw std::runtime_error("output path aliases an input path");
    if (fs::exists(path) && (fs::equivalent(path, local) || fs::equivalent(path, families)))
        throw std::runtime_error("output file aliases an input file");
    std::ofstream stream(path);
    if (!stream.is_open() || !stream.good()) throw std::runtime_error("cannot open output: " + path);
    stream.close();
    if (stream.fail()) throw std::runtime_error("cannot close output: " + path);
}

inline std::size_t validate(int argc, char** argv, bool fixed_k13) {
    if (argc != (fixed_k13 ? 4 : 7)) throw std::runtime_error("incorrect argument count");
    int b5 = 13;
    const int offset = fixed_k13 ? 1 : 4;
    if (!fixed_k13) {
        const auto b3 = integer(argv[1]), b4 = integer(argv[2]), value = integer(argv[3]);
        if (value < 7 || value > 13 || b3 != 18 + 2*value || b4 != 62 - 3*value)
            throw std::runtime_error("profile is outside the B81 fixed-six-block domain");
        b5 = static_cast<int>(value);
    }
    allowed_table(argv[offset]);
    const auto count = five_families(argv[offset + 1], b5);
    writable_output(argv[offset + 2], argv[offset], argv[offset + 1]);
    return count;
}

inline long long keyed_integer(const std::string& token, const std::string& key) {
    const auto prefix = key + "=";
    if (token.rfind(prefix, 0) != 0) throw std::runtime_error("malformed terminal output field");
    const auto value = integer(token.substr(prefix.size()));
    if (value < 0) throw std::runtime_error("negative terminal output count");
    return value;
}

inline void witness_masks(const std::string& line, const std::string& prefix,
                          int size, int count) {
    std::istringstream stream(line);
    std::string token;
    if (!(stream >> token) || token != prefix) throw std::runtime_error("incomplete witness record");
    std::set<long long> seen;
    while (stream >> token) {
        const auto block = integer(token);
        if (block <= 0 || block >= 8192 || popcount(static_cast<unsigned>(block)) != size ||
            !seen.insert(block).second)
            throw std::runtime_error("invalid witness mask");
    }
    if (seen.size() != static_cast<std::size_t>(count)) throw std::runtime_error("incomplete witness block family");
}

inline void validate_output(const std::string& text, int code, std::size_t expected,
                            const std::string& witness, int b5, bool dynamic,
                            bool with_type) {
    if (code != 0 && code != 2) throw std::runtime_error("search returned an unsuccessful exit code");
    std::istringstream lines(text);
    std::string line;
    bool final_seen = false;
    std::size_t systems = 0, survivors = 0;
    std::array<long long,6> final{};
    while (std::getline(lines, line)) {
        if (line.empty()) continue;
        if (final_seen) throw std::runtime_error("unexpected output after final terminal record");
        if (line.rfind("system=", 0) == 0) {
            std::istringstream fields(line);
            std::string token;
            fields >> token;
            if (keyed_integer(token, "system") != static_cast<long long>(++systems))
                throw std::runtime_error("missing or repeated per-system output");
            const auto position = line.rfind(" result=");
            if (position == std::string::npos) throw std::runtime_error("missing per-system decision");
            if (line.substr(position + 8) != "NO") ++survivors;
        } else if (line.rfind("FINAL ", 0) == 0) {
            std::istringstream fields(line);
            std::vector<std::string> tokens;
            std::string token;
            while (fields >> token) tokens.push_back(token);
            if (tokens.size() != 7) throw std::runtime_error("incomplete final terminal record");
            const std::array<std::string,6> keys = {"systems", dynamic ? "survivors" : "line21_survivors",
                "nodes", dynamic ? "full" : "full_four_families", "line_tests", "line_nodes"};
            for (std::size_t i = 0; i < keys.size(); ++i) final[i] = keyed_integer(tokens[i+1], keys[i]);
            final_seen = true;
        } else throw std::runtime_error("unrecognized terminal output line");
    }
    if (!final_seen || systems != expected || final[0] != static_cast<long long>(expected) ||
        final[1] != static_cast<long long>(survivors) || code != (survivors ? 2 : 0))
        throw std::runtime_error("incomplete coverage or inconsistent survivor/exit-code record");
    std::ifstream file(witness);
    if (!file.is_open()) throw std::runtime_error("cannot reopen witness output");
    std::vector<std::string> witness_lines;
    while (std::getline(file, line)) if (line.find_first_not_of(" \t\r\n") != std::string::npos)
        witness_lines.push_back(line);
    if (file.bad()) throw std::runtime_error("witness output read failure");
    if (!survivors) {
        if (!witness_lines.empty()) throw std::runtime_error("unexpected witness for a no-survivor result");
    } else if (dynamic) {
        if (five_families(witness, b5) != survivors) throw std::runtime_error("incomplete survivor output");
    } else {
        const std::size_t stride = with_type ? 3 : 2;
        if (witness_lines.size() != stride*survivors) throw std::runtime_error("incomplete survivor witness output");
        for (std::size_t i = 0; i < witness_lines.size(); i += stride) {
            witness_masks(witness_lines[i], "FIVE", 5, b5);
            witness_masks(witness_lines[i+1], "FOUR", 4, 62-3*b5);
            if (with_type && witness_lines[i+2].rfind("TYPE ", 0) != 0)
                throw std::runtime_error("missing witness type");
        }
    }
}
} // namespace erdos506_audit
#endif

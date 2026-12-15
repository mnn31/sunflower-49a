#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra -Werror direct.cpp -o "$d/direct"
"$d/direct" > "$d/ordered"
python3 -B verify.py "$d/ordered"

GMP ?= /usr
GMPABS := $(abspath $(GMP))
CXXFLAGS = -O3 -march=x86-64-v2 -std=c++17 -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror -pthread
excert_core: excert_core.cpp decimal.hpp mps_reader.hpp witness.hpp scan.hpp elim.hpp kernel.hpp
	g++ $(CXXFLAGS) -I$(GMPABS)/include $< -o $@ -L$(GMPABS)/lib -Wl,-rpath,$(GMPABS)/lib -lgmpxx -lgmp -lz -lbz2
clean:
	rm -f excert_core

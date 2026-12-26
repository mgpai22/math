CXX = g++
CC = gcc
P := third_party/PSLP
PINC := $(addprefix -I$P/include/,PSLP core core/colour_refinement data_structures explorers explorers/dton explorers/fold)
PSRC := $(filter-out %/Debugger.c,$(shell find $P/src -name '*.c' | sort))
POBJ := $(PSRC:$P/src/%.c=build/pslp/%.o)

mps_to_gpu: mps_to_gpu.cpp mps.hpp part.hpp build/libpslp.a
	$(CXX) -std=c++17 -O3 -march=native -fno-fast-math -ffp-contract=off -fopenmp -Wall -Wextra -I$P/include/PSLP -o $@ mps_to_gpu.cpp build/libpslp.a -lcrypto -lz -lbz2 -lpthread

build/libpslp.a: $(POBJ)
	@ar rcs $@ $^

build/pslp/%.o: $P/src/%.c
	@mkdir -p $(@D)
	@$(CC) -std=gnu11 -O3 -march=native -ffp-contract=off -DNDEBUG -D_GNU_SOURCE '-DPSLP_VERSION="f33b3200"' -Wall -include $P/include/core/pslp_namespace.h $(PINC) -c -o $@ $<

clean:
	rm -rf build mps_to_gpu
.PHONY: clean

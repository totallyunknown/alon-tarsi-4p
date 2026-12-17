# Ancillary programs, Section 7. `make` builds everything; `make check` verifies the class tables.
CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17 -pthread
PRIMES = 7 11 13 17 19 23 29 31

all: $(foreach p,$(PRIMES),blocks$(p) minors$(p)) full sum_classes

blocks%: blocks.cpp
	$(CXX) $(CXXFLAGS) -DPRIME=$* $< -o $@
minors%: minors.cpp
	$(CXX) $(CXXFLAGS) -DPRIME=$* $< -o $@
full: full.cpp
	$(CXX) $(CXXFLAGS) $< -o $@
sum_classes: sum_classes.cpp
	$(CXX) $(CXXFLAGS) $< -o $@

check: sum_classes
	@for p in $(PRIMES); do ./sum_classes $$p ../data/classes-$$p.tsv || exit 1; done

clean:
	rm -f $(foreach p,$(PRIMES),blocks$(p) minors$(p)) full sum_classes

.PHONY: all check clean

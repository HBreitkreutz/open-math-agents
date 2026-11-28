# A residue-class restriction at the five-term frontier

The largest five-term-progression-free subset of $\{1,\ldots,117\}$ with at most five members in at least one residue class modulo 5 has **68** members. Consequently any 69-member example must occupy each of the five classes at least six times. This upper bound is computational and uses no imported extremal table, endpoint assumption, or symmetry assumption on the set. [Five-term progression sequence](https://oeis.org/A003004)

The file `witness.txt` lists a 68-element example. Its class sizes, in residues 1, 2, 3, 4, 0, are 17, 16, 3, 16, 16. All five-term progressions miss the example.

## Exhaustive upper bound

Represent a selection within one class by a bit mask. A progression with difference divisible by 5 is entirely within one class. Exhausting all masks gives these possible maxima and counts.

| Class length | Maximum selected | Number of maximizing masks |
|---:|---:|---:|
| 23 | 16 | 619 |
| 24 | 17 | 40 |

There are two classes of length 24 and three of length 23. With a class of size at most two, the other four classes can contribute at most 66, giving at most 68 overall. To obtain 69 with a class of size three, four or five, the other four class sizes must add to 66, 65 or 64 respectively. The program enumerates all such profiles and the admissible masks of each required size. Reflecting the whole interval interchanges two pairs of classes, so three choices for the position of the small class cover all five. Every mask for each representative is considered.

The remaining 1,368 progressions meet all five classes. Fix two dense masks. For a selected point in a third dense mask and a prospective point of the small class, record which points in the fourth dense class would complete a progression. A fourth mask is compatible with a prospective point precisely when its omitted positions contain all of those recorded points. The inverse lookup in the program lists every mask with that property. For each resulting fourth mask, collect all compatible positions in the small class and test whether they can supply the required number of points. Exhaustion gives a maximum of two available positions when three are required, at most three when four are required, and at most four when five are required.

For a five-point class, there are 20 dense profiles up to reflection. The four profiles with the small class in the long residue have at most three available positions. The ten outer-short profiles and six central-short profiles have at most four. Each run permits every endpoint configuration.

## Reproduction

Compile `five_fibres.cpp` with a C++20 compiler. For example, use `c++ -std=c++20 -O3 five_fibres.cpp -o five_fibres`. Run `./five_fibres 3 0`, `./five_fibres 4 0`, and `./five_fibres 5 0`. The second argument zero leaves all positions unrestricted. The optional third argument 0, 2 or 3 restricts a run to one representative position for the sparse class, indexed by the residue of the position minus one. The source checks the two local maxima and the cross-class progression count before starting the search.

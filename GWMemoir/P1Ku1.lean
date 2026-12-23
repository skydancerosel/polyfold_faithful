import GWMemoir.P1Kj24

/-!
# The topology and the zeros of the section, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6 and 1.12
(pp. 5–9), for genus `0`, three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`.

The following statements are transferred from the weights `p1mob8CT.δ` to every strictly increasing
sequence `0 < δ₀ < δ₁ < … < 2π` (`GWMemoir.P1Wt3`); `p1wtT.c δ hδ` is the constant `c` for `δ`:

* `p1kcTop_eq`, `p1kkTop_eq`: the topology of `Z` does not depend on the bounds of the radii and on
  the tree charts;
* `p1kk_id_chart`: the identity of `Z` is given in the charts of two families by sc-diffeomorphisms;
* `p1kf_zero_iff`: in every chart the section vanishes exactly at the maps with `∂̄ u = 0`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kcTop_eq

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kkTop_eq

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kk_id_chart

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kf_zero_iff

end GWMemoir

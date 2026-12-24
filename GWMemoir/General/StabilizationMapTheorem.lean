import GWMemoir.General.StabilizationMapFamily
import GWMemoir.General.StabilizationMapInduction

/-!
# Stabilization in families: the theorem

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 2.17 and Proposition 2.18.
Let `α` be a stable noded surface and `F` a uniformizing family of `α` for the logarithmic gluing profile, and forget the marked
points with labels in `S`, where `2g + m ≥ 3` for the number `m` of the other marked points.  Near the centre the
stabilizations of the surfaces of `F` without these points are the members of a uniformizing family, with parameters which
depend smoothly on the parameters of `F`, and with inclusions which depend continuously on them.  The number of the nodes and of
the components which become unstable is arbitrary.

The hypothesis `HasUniversalFamilies L .logarithmic` is the existence of the families of Theorems 2.13 and 2.19.

## Main results

* **`stabilizationInFamilies`**.
-/

set_option autoImplicit false

namespace GWMemoir.General

/-- **Stabilization in families** (Lemma 2.17, Proposition 2.18). -/
theorem stabilizationInFamilies {L : Type} (hU : HasUniversalFamilies L .logarithmic) : StabilizationInFamilies L :=
  stabilizationInFamilies_of_single (fun _ _ _ hα hst hz h3 F => exists_hasStabilizationGerm_single hU hα hst hz h3 F) hU

end GWMemoir.General

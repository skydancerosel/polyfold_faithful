import Polyfold.Chapter2.StrongBundle

/-!
# Memoir §2.2: sc-smooth splicings and their splicing cores

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2, p. 31.

The book (HWZ 2021) has sc-smooth retractions (`Polyfold.ScRetraction`, Definition 2.1.1) and
sc-smooth retracts (`Polyfold.IsScRetract`, Definition 2.1.3), but no splicings; the memoir
introduces them on p. 31 as "the distinguished sc-smooth retracts":

> We consider a relatively open subset `V` of a partial quadrant `C` in the sc-Banach space `W`
> and let `E` be another sc-Banach space. Then we consider a family `π_v : E → E` of linear
> bounded projections parametrized by `v ∈ V` such that the map `π : V ⊕ E → E` defined by
> `π(v, e) = π_v(e)` is sc-smooth. [...] The triple `S = (π, E, V)` is called an sc-smooth
> splicing. The associated splicing core `K = K^S` is the set `K = {(v, e) ∈ V ⊕ E | π_v(e) = e}`.

and then states that `r(v, e) = (v, π_v(e))` is an sc-smooth retraction of `V ⊕ E`, relatively
open in the partial quadrant `C ⊕ E`, onto `r(V ⊕ E) = K`.

* `ScSplicing`: the definition, with `π_v` bounded linear projections of `E₀` and `π`
  sc-smooth on `V ⊕ E = V ×ˢ E₀ ⊆ (W ⊕ E)₀`.
* `ScSplicing.core`: the splicing core `K^S`.
* `ScSplicing.retraction`: `r(v, e) = (v, π_v e)`, an sc-smooth retraction in the sense of the
  book on `V ⊕ E ⊆ C ⊕ E`; `ScSplicing.retraction_retract`: its retract `r(V ⊕ E)` is `K^S`;
  `ScSplicing.isScRetract_core`: `(K^S, C ⊕ E, W ⊕ E)` is an sc-smooth retract.
-/

open Set Function

noncomputable section

namespace GWMemoir

open Polyfold

/-- **An sc-smooth splicing** (Memoir §2.2, p. 31): a relatively open subset `V` of a partial
quadrant `C` in `W`, and bounded linear projections `π_v : E₀ → E₀`, `v ∈ V`, such that
`π : V ⊕ E → E`, `π(v, e) = π_v(e)`, is sc-smooth.  The map `v ↦ π_v` is a total function on `W₀`;
only its values on `V` matter.  (As the memoir points out, `v ↦ π_v` need not be continuous in the
operator topology.) -/
structure ScSplicing (W E : ScBanach) (C : Set (W 0)) where
  /-- The parameter set `V`, relatively open in `C`. -/
  V : Set (W 0)
  /-- The family `v ↦ π_v`. -/
  proj : W 0 → E 0 →L[ℝ] E 0
  relOpen : IsRelOpenInQuadrant W C V
  /-- Every `π_v`, `v ∈ V`, is a projection. -/
  idem : ∀ v ∈ V, (proj v).comp (proj v) = proj v
  /-- `π : V ⊕ E → E`, `(v, e) ↦ π_v(e)`, is sc-smooth. -/
  isScSmooth : IsScSmooth (E := W.prod E) (F := E) (V ×ˢ univ) fun p => proj p.1 p.2

namespace ScSplicing

variable {W E : ScBanach} {C : Set (W 0)} (S : ScSplicing W E C)

/-- The map `π : V ⊕ E → E`, `π(v, e) = π_v(e)`. -/
def pi (p : (W.prod E) 0) : E 0 := S.proj p.1 p.2

lemma proj_proj {v : W 0} (hv : v ∈ S.V) (e : E 0) : S.proj v (S.proj v e) = S.proj v e :=
  congrArg (fun L : E 0 →L[ℝ] E 0 => L e) (S.idem v hv)

/-- **The splicing core** `K^S = {(v, e) ∈ V ⊕ E | π_v(e) = e}` (Memoir p. 31). -/
def core : Set ((W.prod E) 0) := {p | p.1 ∈ S.V ∧ S.proj p.1 p.2 = p.2}

/-- The map `r : V ⊕ E → V ⊕ E`, `r(v, e) = (v, π_v(e))` (Memoir p. 31). -/
def retr (p : (W.prod E) 0) : (W.prod E) 0 := (p.1, S.proj p.1 p.2)

lemma relOpen_prod : IsRelOpenInQuadrant (W.prod E) (C ×ˢ univ) (S.V ×ˢ univ) :=
  S.relOpen.prod_univ E

lemma isScSmooth_retr : IsScSmooth (E := W.prod E) (F := W.prod E) (S.V ×ˢ univ) S.retr :=
  ((ScBanach.prodFstOp W E).isScSmooth S.relOpen_prod.isScDomain).scPair
    S.relOpen_prod.isScDomain S.isScSmooth

/-- **The retraction of a splicing** (Memoir p. 31): `r(v, e) = (v, π_v(e))` is an sc-smooth
retraction (`Polyfold.ScRetraction`, Definition 2.1.1 of the book) on the relatively open subset
`V ⊕ E` of the partial quadrant `C ⊕ E` in `W ⊕ E`. -/
def retraction : ScRetraction (W.prod E) (C ×ˢ univ) where
  U := S.V ×ˢ univ
  toFun := S.retr
  relOpen := S.relOpen_prod
  mapsTo _ hp := ⟨hp.1, mem_univ _⟩
  isScSmooth := S.isScSmooth_retr
  idem p hp := Prod.ext rfl (S.proj_proj hp.1 p.2)

lemma retraction_apply (p : (W.prod E) 0) : S.retraction p = (p.1, S.proj p.1 p.2) := rfl

lemma retraction_U : S.retraction.U = S.V ×ˢ univ := rfl

/-- `r(V ⊕ E) = K^S` (Memoir p. 31). -/
theorem retraction_retract : S.retraction.retract = S.core := by
  ext p
  rw [ScRetraction.mem_retract_iff]
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨hp.1, congrArg Prod.snd he⟩
  · rintro ⟨hv, he⟩
    exact ⟨⟨hv, mem_univ _⟩, Prod.ext rfl he⟩

/-- **The splicing core is an sc-smooth retract** (Memoir p. 31): `(K^S, C ⊕ E, W ⊕ E)` is an
sc-smooth retract in the sense of Definition 2.1.3 of the book. -/
theorem isScRetract_core : IsScRetract (W.prod E) (C ×ˢ univ) S.core :=
  ⟨S.retraction, S.retraction_retract⟩

end ScSplicing

end GWMemoir

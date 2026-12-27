import SFT.Orientation.BreakRelated
import SFT.Orientation.VariationsAnchors

/-!
# The constraints which come from points of the building at the face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `y` be a building with one floor and without nodes, isomorphic to the member `Ψ'(p₀')` of a chart `X'` centred at a building with several floors, and let `F` be a finite set of points with constraints of `X'`.

* `CentreSetup.glPoint`: the point of `y` which corresponds to a point of `X'`.
* **`CentreSetup.glFree`**: the constraints at the points of `y` which correspond to `F`. The anchors are those of the floor of the point in `X'`.
* **`CentreSetup.glFree_con`**: the element `w₁` of the glued family of `exists_related_glued` satisfies these constraints.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)

namespace CentreSetup

/-! ## 1. The points -/

/-- **The point of `y` which corresponds to the point `x` of `X'`.** -/
def glPoint (x : (NodedSurface.sigma X'.Y).S) : S.T.i.X.Srf.S := C.glIso.symm.φ (Perturbation.Change.toGl X' p₀' x)

theorem glIso_glPoint (x : (NodedSurface.sigma X'.Y).S) : C.glIso.φ (S.glPoint C x) = Perturbation.Change.toGl X' p₀' x := C.glIso.φ.apply_symm_apply _

/-- Off the discs different points have different images. -/
theorem glPoint_injOn : InjOn (S.glPoint C) {x | Perturbation.Change.OffDiscs X' x} := fun x hx x' hx' h => by
  have h1 : Perturbation.Change.toGl X' p₀' x = Perturbation.Change.toGl X' p₀' x' := by rw [← S.glIso_glPoint C x, ← S.glIso_glPoint C x', h]
  obtain ⟨c, x⟩ := x
  obtain ⟨c', x'⟩ := x'
  obtain rfl : c = c' := congrArg Sigma.fst h1
  have h2 := sigma_mk_injective (β := fun c' => (X'.glPieces p₀' c').S) h1
  exact congrArg _ (eq_of_proj_mark (Perturbation.Change.mem_dom_of_offDiscs hx p₀') (Perturbation.Change.mem_dom_of_offDiscs hx' p₀') hx' h2)

/-- The point with its image, if it is off the discs and not a puncture. -/
def corrOf {x : (NodedSurface.sigma X'.Y).S} (h : Perturbation.Change.OffDiscs X' x) (h' : x ∉ X'.B.punct) : S.Corr C := ⟨(x, S.glPoint C x), h, h', S.glIso_glPoint C x⟩

theorem _root_.SFT.ChartData.off_con {x : (NodedSurface.sigma X'.Y).S} (h : x ∈ X'.K.pts) : Perturbation.Change.OffDiscs X' x ∧ x ∉ X'.B.punct := special_off (X := X') (c := x.1) (v := x.2) (Or.inl h)

theorem _root_.SFT.ChartData.off_anchor {x : (NodedSurface.sigma X'.Y).S} {j : Fin (X'.B.top + 1)} (h : x ∈ X'.A.Υ j) : Perturbation.Change.OffDiscs X' x ∧ x ∉ X'.B.punct := special_off (X := X') (c := x.1) (v := x.2) (Or.inr ⟨j, h⟩)

/-! ## 2. The constraints -/

/-- **The linear map of the constraint at the point of `y` which corresponds to `z`**: the component normal to the submanifold of `z`, and the `ℝ`-component if `z` is of the second kind. -/
def glConL (z : (NodedSurface.sigma X'.Y).S) : (ℝ × (Fin S.T.i.X.N → ℝ)) →L[ℝ] RN (X'.K.type z).d × (Fin (levN X' z) → ℝ) :=
  ((trL S.𝒜.emb (X'.K.type z).H (S.T.i.X.B.u (S.glPoint C z))).comp (ContinuousLinearMap.snd ℝ ℝ (Fin S.T.i.X.N → ℝ))).prod (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ (Fin S.T.i.X.N → ℝ))

open Classical in
/-- **The constraints at the points of `y` which correspond to the points `F` of `X'`.** The values are the components normal to the submanifold of the point in `X'`, and the `ℝ`-component relative to the anchors of its floor, if the point is of the second kind. -/
def glFree (F : Finset (NodedSurface.sigma X'.Y).S) (hF : F ⊆ X'.K.pts) : FreeCon (endSystem δ S.T.i.X.hB) (Fin S.T.i.X.N) F fun z => RN (X'.K.type z).d × (Fin (levN X' z) → ℝ) where
  pt z := S.glPoint C z
  inj z z' h := Subtype.ext (S.glPoint_injOn C (off_con (hF z.2)).1 (off_con (hF z'.2)).1 h)
  off z := Corr.notMem_pts S C (S.corrOf C (off_con (hF z.2)).1 (off_con (hF z.2)).2)
  Υ z := (X'.A.Υ (flo X'.hB z)).image (S.glPoint C)
  nonempty z := (X'.A.nonempty _).image _
  offΥ z x hx := by
    obtain ⟨x, h, rfl⟩ := Finset.mem_image.1 hx
    exact Corr.notMem_pts S C (S.corrOf C (off_anchor h).1 (off_anchor h).2)
  L z := S.glConL C z

variable {F : Finset (NodedSurface.sigma X'.Y).S} (hF : F ⊆ X'.K.pts)

theorem glFree_card (z : F) : ((S.glFree C F hF).Υ z).card = (X'.A.Υ (flo X'.hB z)).card := by
  classical
  exact Finset.card_image_of_injOn fun x hx x' hx' h => S.glPoint_injOn C (off_anchor hx).1 (off_anchor hx').1 h

theorem glFree_sum (z : F) (f : S.T.i.X.Srf.S → ℝ) : ∑ x ∈ (S.glFree C F hF).Υ z, f x = ∑ x ∈ X'.A.Υ (flo X'.hB z), f (S.glPoint C x) := by
  classical
  exact Finset.sum_image fun x hx x' hx' h => S.glPoint_injOn C (off_anchor hx).1 (off_anchor hx').1 h

set_option maxHeartbeats 800000 in
/-- **The element of the glued family satisfies the constraints at the points `F`**, if its values off the discs are the derivatives of the glued map in a direction of the transition, up to a common shift. -/
theorem glFree_con (hr : ∀ l, p₀'.1.1 l ≠ 0) (D₀' : PunctChoice (endSystem δ S.T.i.X.hB) J S.T.i.X.B.a S.T.i.X.B.u) (q : S.Src 0)
    {w : Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)} {r : ℝ}
    (hw : ∀ p : S.Corr C, S.cvG C p.1.2 (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) p.1.2 w) = X'.glDer p₀' p.1.1 (S.dtrG C (S.Dgc q)) + (r, 0)) :
    (S.glFree C F hF).con S.𝒜 S.h D₀' (le_refl 2) 0 w = 0 := funext fun z => by
  have hz := hF z.2
  let ev : S.T.i.X.Srf.S → ℝ × (Fin S.T.i.X.N → ℝ) := fun y => fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (D₀'.fields S.𝒜 S.h) (le_refl 2) y w
  let c : S.Corr C := S.corrOf C (off_con hz).1 (off_con hz).2
  have h1 : ∀ p : S.Corr C, (ev p.1.2).1 = (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 p.1.1 (S.dtrG C (S.Dgc q)).1.2.2).1 + X'.shDer p₀'.1.1 (flo X'.hB p.1.1) (S.dtrG C (S.Dgc q)).1.1 + r := fun p => congrArg Prod.fst (hw p)
  have h2 : (S.glFree C F hF).lvl S.𝒜 S.h D₀' (le_refl 2) 0 z w = X'.shDer p₀'.1.1 (flo X'.hB z) (S.dtrG C (S.Dgc q)).1.1 + r := by
    have h3 : ∀ x ∈ X'.A.Υ (flo X'.hB z), (ev (S.glPoint C x)).1 = (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x (S.dtrG C (S.Dgc q)).1.2.2).1 + (X'.shDer p₀'.1.1 (flo X'.hB z) (S.dtrG C (S.Dgc q)).1.1 + r) := fun x hx => by
      have k := h1 (S.corrOf C (off_anchor hx).1 (off_anchor hx).2)
      change (ev (S.glPoint C x)).1 = (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x (S.dtrG C (S.Dgc q)).1.2.2).1 + X'.shDer p₀'.1.1 (flo X'.hB x) (S.dtrG C (S.Dgc q)).1.1 + r at k
      rw [show flo X'.hB x = flo X'.hB z from Fin.ext (X'.A.floor _ x hx)] at k
      rw [k, add_assoc]
    have hc : ((X'.A.Υ (flo X'.hB z)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty _))
    rw [FreeCon.lvl_apply, S.glFree_sum C hF z fun x => (ev x).1, S.glFree_card C hF z, Finset.sum_congr rfl h3, Finset.sum_add_distrib, S.anchors_glued C q, zero_add, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc]
  rw [FreeCon.con_apply, h2]
  refine Prod.ext ?_ (funext fun i => ?_)
  · change trL S.𝒜.emb (X'.K.type z).H (S.T.i.X.B.u (S.glPoint C z)) ((ev (S.glPoint C z)).2 - 0) = 0
    have hoff := Corr.notMem_pts S C c
    obtain ⟨v, hv⟩ := exists_aP S.𝒜 (S.T.i.X.B.u (S.glPoint C z)) (ev (S.glPoint C z))
    rw [show S.𝒜.aP (emC S.T.i.X.L (S.T.i.X.B.u (S.glPoint C z))) (ev (S.glPoint C z)) = ev (S.glPoint C z) from aP_fullEv S.𝒜 S.h (le_refl 2) 0 D₀' w hoff] at hv
    have hv2 : (ev (S.glPoint C z)).2 = tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (S.glPoint C z)) v := congrArg Prod.snd hv
    have h4 := S.der_eq_zero C hr q (ζ := ev (S.glPoint C z)) (r := -r) c hz (eq_add_of_sub_eq ((sub_eq_add_neg _ _).trans ((congrArg (X'.glDer p₀' z (S.dtrG C (S.Dgc q)) + ·) (Prod.ext (neg_neg r) neg_zero)).trans (hw c).symm))) hv2
    rw [sub_zero, hv2, trL_tan]
    exact h4
  · have hj : 0 < levN X' z := i.pos
    have hl : (X'.K.type z).lev.isSome := by
      rw [levN] at hj
      split_ifs at hj with h
      · exact h
      · exact absurd hj (lt_irrefl _)
    change (ev (S.glPoint C z)).1 - (X'.shDer p₀'.1.1 (flo X'.hB z) (S.dtrG C (S.Dgc q)).1.1 + r) = 0
    rw [show (ev (S.glPoint C z)).1 = _ from h1 c, sub_eq_zero]
    change (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 z (S.dtrG C (S.Dgc q)).1.2.2).1 + X'.shDer p₀'.1.1 (flo X'.hB z) (S.dtrG C (S.Dgc q)).1.1 + r = _
    rw [S.lev_glued C q hz hl, zero_add]

end CentreSetup

end All

end SFT

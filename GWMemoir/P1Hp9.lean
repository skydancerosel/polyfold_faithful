import GWMemoir.P1Hp8

/-!
# The conditions of the natural orientation on the finite families of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), for the charts of two finite families `X`, `Y` below the size of a system
(`GWMemoir.P1Zb20`), as bundle data `p1hmUA` over the space of all stable maps (`GWMemoir.P1Hm9`).

* **`p1hp_glue_eq`**: the points with a smooth domain are the glued points `p1ohGlue`;
* **`p1hpW_or`**, **`p1hmUA_or`**: every chart of the families satisfies `P1hpOr`;
* `P1hpAll`, **`p1hpZH_exists`**: there is a family with bundle data which satisfies the conditions
  `P1hmZH` and `P1hpOr` together, with a locally finite shrinking and an orientation of `∂̄_J`;
* **`p1hpOr_of_cover`**: with the comparisons of `P1hmZH` and smooth charts in the family, only the
  thinness of the points with a nodal domain remains;
* **`p1hpUJ_eq`**: the structure `ζ ↦ -ζ ∘ j` of the two families is `p1hpJ`;
* **`p1hpU_rd_nat`**: the orientation on `W_{X,Y}` which is complex at the glued maps, read over a
  chart, is the natural orientation of the chart;
* **`p1hpZ_rd_zb`**: over every shrunk chart the natural orientation of `W → Z` is the restriction
  of the one of `W_{X,Y}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The points with a smooth domain -/

theorem p1hp_glue_iff {nN nT nC : ℕ} (D : P1GData2 nN nT nC) :
    ∀ (i : P1GIdx nN nT nC) (q : (p1g2Psi D i).O), q ∈ p1ohGlue D i ↔ P1p12Gl D i q
  | .sm, _ => Iff.rfl
  | .N _ _, _ => Iff.rfl
  | .T _, _ => by
    have hs : Subsingleton (Fin sphTree2.k) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨fun h => h p1nbJ, fun h k => by rw [Subsingleton.elim k p1nbJ]; exact h⟩
  | .C _ _, _ => Iff.rfl

section One

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X : P1zbFam} (hX : P1zbAdm σ X)
  (HX : P1zbIn X)

include S hX in
/-- **The points of a chart with a smooth domain are the glued points.** -/
theorem p1hp_glue_eq (i : P1GIdx X.nN X.nT X.nC) :
    p1hpGl (p1zbW X HX i) = p1ohGlue X.F i := by
  ext q
  refine Iff.trans ?_ (p1hp_glue_iff X.F i q).symm
  constructor
  · rintro ⟨φ⟩
    by_contra hq
    exact (p1pq_isEmpty_nodal X.F hq (α := p1zfo X.F i q) (p1hp_nodes_of_iso φ)).false
      (StableMap.Iso.refl _)
  · intro hq
    by_cases hi : i = .sm
    · subst hi; exact ⟨NodalSurface.Iso.refl sphere3⟩
    · exact p1hs_dom_iso ((S.adm hX).cls i q).1 (p1pq_nodes_gl X.F hi hq)

include S hX in
/-- **Every chart of a family of small size satisfies the condition of the natural
orientation.** -/
theorem p1hpW_or (i : P1GIdx X.nN X.nT X.nC) : P1hpOr (p1zbW X HX i) := by
  refine P1hpOr.of_smooth ?_ (fun x => ((S.adm hX).cls i x).1) (fun x => ((S.adm hX).cls i x).2)
    p1mob8CT.hδ0 p1mob8CT.hmono fun K R hR _ => p1hp_loc_all S hX HX i K hR
  exact (p1hp_glue_eq S hX HX i).symm ▸ p1ohGlue_thin X.F i

end One

section Two

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

/-- **The bundle data on the charts of two families satisfy the condition of the natural
orientation.** -/
theorem p1hmUA_or : ∀ i, P1hpOr (p1hmUA S hX hY HX HY i).toB
  | .inl i => p1hpW_or S hX HX i
  | .inr i => p1hpW_or S hY HY i

/-- The conditions `P1hmZH` on the charts of two families. -/
theorem p1hpU_zh : P1hmZH (p1zfUPsi X.toP1zfPack Y.toP1zfPack) (p1hmUA S hX hY HX HY) (6 : ℕ) := by
  have e : ((6 : ℕ) : ℤ) = 6 := Nat.cast_ofNat
  rw [e]
  exact p1hmU_witness S hX hY HX HY

end Two

/-- **All conditions on a family with bundle data together**: `P1hmZH` and `P1hpOr`, and there are
a locally finite shrinking and, for it, an orientation of `∂̄_J` on `W → Z`. -/
def P1hpAll {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    (Φ : κ → (t4gCat Ob haut).Uniformizer) (A : ∀ i, P1hmBd (Φ i)) (n : ℕ) : Prop :=
  ∃ h : P1hmZH Φ A n, (∀ i, P1hpOr (A i).toB) ∧
    ∃ T : P1hmShr Φ, ∀ k' δ', Nonempty (OrientationRep (p1hmZDbar h T k' δ'))

/-- The first two conditions give the rest. -/
theorem p1hpAll_of {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ} (h : P1hmZH Φ A n)
    (hO : ∀ i, P1hpOr (A i).toB) : P1hpAll Φ A n :=
  ⟨h, hO, h.exists_shr.elim fun T => ⟨T, fun k' δ' => p1hpZ_exists_or h T k' δ' hO⟩⟩

/-- **There is a family with bundle data which satisfies all conditions together.** -/
theorem p1hpZH_exists : ∃ (X : P1zbFam)
    (A : ∀ i, P1hmBd (p1zfUPsi X.toP1zfPack X.toP1zfPack i)),
    P1hpAll (p1zfUPsi X.toP1zfPack X.toP1zfPack) A 6 := by
  obtain ⟨σ, ρ, S⟩ := p1zb_exists_sys
  obtain ⟨σ', h⟩ := p1zb_dat_of_model σ
  obtain ⟨M, hM, -, hw⟩ := p1wi_exists_model σ'
  obtain ⟨X, hX, HX, -⟩ := h M hM hw
  exact ⟨X, p1hmUA S hX hX HX HX,
    p1hpAll_of (p1hpU_zh S hX hX HX HX) (p1hmUA_or S hX hX HX HX)⟩

/-- **`P1hpOr` from the comparisons within the family**: if the points with a nodal domain are thin
in every chart, and every object with domain `S²` is isomorphic to an object of a member
`p1hsB K hR` of the family with `0 < δ₀`, then all charts satisfy `P1hpOr`. -/
theorem p1hpOr_of_cover {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℤ} (h : P1hmZH Φ A n)
    (ht : ∀ i, P1ohThin (p1hpGl (A i).toB))
    (hs : ∀ i, ∀ x ∈ p1hpGl (A i).toB, ∃ (j : κ) (K : P1hsCen) (R : ℝ) (hR : 0 < R)
      (y : (A j).toB.O), 0 < K.C.δ 0 ∧ (A j).toB = p1hsB K hR d ∧
        Nonempty (((A i).toB.ob x).Iso ((A j).toB.ob y))) (i : κ) : P1hpOr (A i).toB where
  thin := ht i
  loc x hx _ := by
    obtain ⟨j, K, R, hR, y, hδ, e, hi⟩ := hs i x hx
    have h1 := h.hAL i j x y hi
    revert h1 y
    rw [e]
    exact fun y _ h1 => ⟨K, R, hR, y, hδ, h1⟩

/-! ## 2. The structure on the fibres -/

/-- `ξ ∘ j ∘ j ∘ j = -ξ ∘ j`. -/
lemma p1hp_j_cube {m : ℕ} {X : NodalSurface m} (ξ : Form E2 X) :
    (fun p => (((ξ p).comp (X.j.J p)).comp (X.j.J p)).comp (X.j.J p)) = p1hpNj ξ := by
  funext p
  ext1 w
  have hj := congrArg (fun L : E2 →L[ℝ] E2 => L (X.j.J p w)) (X.j.sq p)
  change ξ p (X.j.J p (X.j.J p (X.j.J p w))) = -(ξ p (X.j.J p w))
  have hj' : X.j.J p (X.j.J p (X.j.J p w)) = -(X.j.J p w) := hj
  rw [hj', map_neg]

section Str

variable (X : P1zbFam) (HX : P1zbIn X)

/-- The representation on the fibre over `x` in terms of the realisation of the family. -/
theorem p1hpRep_real (i : P1GIdx X.nN X.nT X.nC) (x : (p1zbW X HX i).O)
    (v : (p1zbW X HX i).p ⁻¹' {x}) (ξ : Form E2 ((p1zbW X HX i).ob x).dom) :
    P1hpRep (p1zbW X HX i) x v ξ ↔
      (p1zbRl X HX).Rep i x ((p1gbAllB (p1zbNd X HX) i).fiber x v) ξ := by
  obtain ⟨k, rfl⟩ := v
  exact p1hpRep_iff (p1zbW_good HX i) k ξ

/-- `-J v = J (J (J v))`, read on the fibres. -/
lemma p1hpW_cj (i : P1GIdx X.nN X.nT X.nC) (x : (p1gbΨ X.F HX.choose HX.choose_spec i).O)
    (v : (p1gbAllB (p1zbNd X HX) i).p ⁻¹' {x}) :
    (p1gbAllB (p1zbNd X HX) i).fiber x
      (p1zbCJ (p1gbAllB (p1zbNd X HX)) (p1zbJN X HX) i x v) =
        p1zbJA X HX i x (p1zbJA X HX i x (p1zbJA X HX i x
          ((p1gbAllB (p1zbNd X HX) i).fiber x v))) :=
  (((p1gbAllB (p1zbNd X HX) i).fiber x).apply_symm_apply _).trans
    (p1ohJA_sq X.CF HX.choose HX.choose_spec X.hrN X.hrT X.hrC i x _).symm

/-- **`-J_i(x)` represents `ξ ↦ -ξ ∘ j`.** -/
theorem p1hpW_isJ (i : P1GIdx X.nN X.nT X.nC) (x : (p1zbW X HX i).O) :
    P1hpIsJ (p1zbW X HX i) x
      (p1zbCJ (p1gbAllB (p1zbNd X HX)) (p1zbJN X HX) i x) := by
  intro v ξ h
  refine (p1hpRep_real X HX i x _ _).2 ?_
  have h1 := (p1hpRep_real X HX i x v ξ).1 h
  have h3 := p1zbRl_cx X HX i x _ _ (p1zbRl_cx X HX i x _ _ (p1zbRl_cx X HX i x _ _ h1))
  have h4 := (congrArg ((p1zbRl X HX).Rep i x _) (p1hp_j_cube ξ)).mp h3
  exact (congrArg (fun w => (p1zbRl X HX).Rep i x w (p1hpNj ξ)) (p1hpW_cj X HX i x v)).mpr h4

end Str

section Union

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

local notation "aX" => P1zbSys.adm S hX
local notation "aY" => P1zbSys.adm S hY
local notation "UD" => p1zbUD (aX) (aY) HX HY
local notation "UG" => p1zbUG (aX) (aY) HX HY
local notation "UT" => p1zbUT S hX hY HX HY
local notation "HC" => p1zbU_hcov (aX) (aY)
local notation "HG" => p1zbU_hG (aX) (aY)
local notation "HS" => p1zbU_memS (aX) (aY)
local notation "SP" => p1zbUT_spec S hX hY HX HY

/-- **The structure `ζ ↦ -ζ ∘ j` of the two families is the one of the bundle charts.** -/
theorem p1hpUJ_eq : ∀ i, p1zbCJ (UD) (p1zbUJ S hX hY HX HY) i = p1hpJ (p1hmUA S hX hY HX HY i).toB
  | .inl i => funext fun x => (p1hpJ_eq (p1zbW_good HX i) (p1hpW_isJ X HX i x)).symm
  | .inr i => funext fun x => (p1hpJ_eq (p1zbW_good HY i) (p1hpW_isJ Y HY i x)).symm

/-- The points with a smooth domain are the glued points of the two families. -/
theorem p1hpU_gl : ∀ i, p1hpGl (p1hmUA S hX hY HX HY i).toB = p1zbUGl S hX hY i
  | .inl i => p1hp_glue_eq S hX HX i
  | .inr i => p1hp_glue_eq S hY HY i

/-- **The orientation on `W_{X,Y}` which is complex at the glued maps, read over a chart, is the
natural orientation over the chart.** -/
theorem p1hpU_rd_nat {o : P1zbUOr S hX hY HX HY} (ho : P1zbUNat S hX hY HX HY o) (i) :
    P1hpNat (A := (p1hmUA S hX hY HX HY i).toB) (p1hmUA_ok S hX hY HX HY i).fr
      (p1zbURd S hX hY HX HY i o) := by
  refine ⟨p1zbMRs_isSectionOr (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_tame S hX hY HX HY)
    (p1zbU_bump S hX hY HX HY) (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY)
    (p1zbUCh_bump S hX hY) (p1zbUPt X.toP1zfPack Y.toP1zfPack) i ho.1, fun x hx hs => ?_⟩
  rw [p1hpU_gl S hX hY HX HY i] at hx
  have h := p1zbMRs_cx (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_bump S hX hY HX HY)
    (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY) (p1zbUCh_bump S hX hY)
    (p1zbUPt X.toP1zfPack Y.toP1zfPack) (fun w v => crossL w v) (p1zbUZ S hX hY)
    (p1zbUJ S hX hY HX HY) i hs fun hs' => ho.2 i x hs' hx
  rw [p1hpUJ_eq S hX hY HX HY i] at h
  exact h

/-- **On the finite families the orientation of `W → Z` is the natural one of `W_{X,Y}`**: read over
every shrunk chart `V_i ⊆ O_i` it is the restriction of the orientation of `W_{X,Y}` which is
complex at the glued maps, read over the chart `O_i`. -/
theorem p1hpZ_rd_zb
    (h : P1hmZH (p1zfUPsi X.toP1zfPack Y.toP1zfPack) (p1hmUA S hX hY HX HY) (6 : ℕ))
    (T : P1hmShr (p1zfUPsi X.toP1zfPack Y.toP1zfPack)) {k' : ℕ} {δ' : ℝ}
    {o : P1hpZOr h T k' δ'} (ho : P1hpZNat h T o) {o' : P1zbUOr S hX hY HX HY}
    (ho' : P1zbUNat S hX hY HX HY o') (i : T.Idx) (a : (p1hmZA h T i).toB.O)
    (hs : a ∈ (p1hmZA h T i).toB.P.smoothSet) :
    p1hpZ_rd h T i o a hs =
      (p1hpZInc h T i).orxVia
        (p1hmZA_ok h T i).fr.toIsScFredholmSection (h.ok i.1).fr.toIsScFredholmSection
        ((p1hpZInc_cmp h T i).sec (h.ok i.1).good (p1hpBd_isSec _) (p1hpBd_isSec _)
          (p1hmZA_ok h T i).rep (h.ok i.1).rep)
        (p1hmZA_ok h T i).bump.hasScPlusSectionsThrough (h.ok i.1).bump.hasScPlusSectionsThrough
        (mem_univ a) hs (p1zbURd S hX hY HX HY i.1 o' ((p1hpZInc h T i).ϕ a)
          (((p1hpZInc h T i).mem_smoothSet_iff (mem_univ a)).1 hs)) :=
  p1hpZ_rd_big h T (p1hmUA_or S hX hY HX HY) i ho (p1hpU_rd_nat S hX hY HX HY ho' i.1) a hs

end Union

end GWMemoir

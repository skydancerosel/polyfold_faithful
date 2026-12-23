import GWMemoir.P1Kt7
import GWMemoir.P1Kt12

/-!
# The levels of the bundle `W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), for genus `0`,
three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`: level `(m, k)` of `W`, `0 ≤ k ≤ m + 1`,
consists of the classes `[α, ξ]` with `α` of class `(m + 3, δ_m)` and `ξ` of class `(k + 2, δ_k)`.

* `p1kt_wrep`: every stable map of the space is isomorphic to the map of a point of a chart over which
  the levels of the bundle chart are read from the classes;
* **`p1kt_wfam_level`**: the double filtration of every bundle chart, at every point;
* `p1kt_pt_rep`, `p1kt_pt_exists`: the vectors of the bundle charts which give a point of `W`;
* `P1ktWLevel`: level `(m, k)` of `W`; **`p1kt_wtot_level`**: its points are the classes above.

The weights are `p1mob8CT.δ`; for every sequence of weights see `GWMemoir.P1Kt14`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

/-! ## 1. The base point -/

section Rem

/-- The base point of a vector of level `(m, k)` is on level `m`. -/
theorem p1kt_dl_base {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
    [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {m k : ℕ}
    (hk : k ≤ m + 1) {y : Y} (h : y ∈ B.doubleLevel m k) : P y ∈ PX.levelSet m := by
  obtain ⟨c, hc, hy⟩ := B.atlas.cover y
  have hx : P y ∈ c.φ.source := by rw [c.source_eq] at hy; exact hy
  rw [PX.mem_levelSet_iff c.isChart hx, ← c.covers _ hy]
  exact ((B.mem_doubleLevel_iff hc hy hk).1 h).1

end Rem

/-! ## 2. The points over the gluing parameter `0` -/

section Zero

variable (B : P1hiBase) (Q : P1hiExt B)

/-- **Every stable map of the space is isomorphic to the map of a point `x` of a chart of the family
at which the levels of `O` and, over the points of level `m`, of the bundle chart are read from the
classes of the map and of the forms.** -/
theorem p1kt_wrep (α : p1hmZCat.Obj) : ∃ (i : P1hiIdx B Q) (x : (p1hiFam i).O),
    Nonempty (StableMap.Iso α.1 ((p1hiFam i).obj x).1) ∧
    ∀ m k, k ≤ m + 1 → x ∈ (p1hiFam i).P.levelSet m →
      P1ktWp (p1keBd i).toB k (p1mob8CT.δ k) m x := by
  obtain ⟨u, hu⟩ := p1hs_countable
  obtain ⟨rN, hrN, hNc⟩ := p1hi_exists_Nc B
  obtain ⟨rT, hrT, hTc⟩ := p1hi_exists_Tc B
  obtain ⟨rC, hrC, hCc⟩ := p1hi_exists_Cc B
  have qN := (p1hiSmN_of_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (Q := P1hiNc B) hrN fun r _ h => hNc r h).and _ _ _ _ _ Q.smN
  have qT := (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hrT one_pos fun r t _ h _ h' =>
    hTc r h t h').and _ Q.smT
  have qC := (p1hiSmC_of_rad B.CC (Q := P1hiCc B) hrC fun r _ h => hCc r h).and _ Q.smC
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  cases t with
  | sm =>
    have hn : α.1.dom.nodes = ∅ := by
      obtain ⟨D, x₀, hd, U, ⟨F⟩⟩ := ht
      cases hd
      have h1 := F.φ.nodes
      have h2 : (U.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
      rw [h2] at h1
      exact image_eq_empty.1 h1
    obtain ⟨n, m, z, hz⟩ := hu p1zfd α.1 hg hn hc p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    exact ⟨.sm (u n) (m + 1) (Nat.cast_add_one_pos m), z, hz, fun l k hk hx =>
      p1kt_w_sm (p1hiCen (u n)) (Nat.cast_add_one_pos m) hk z hx⟩
  | nod s =>
    obtain ⟨TN, -, okN, covN⟩ := p1hi_countable_nod (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff
      (fun j => (B.N_h1 j).ge) (B.CN.hδ 0) qN
    obtain ⟨D, hD, h, x, -, h0, hx⟩ := covN ht
    exact ⟨.N D h (okN _ hD).2.1 (okN _ hD).2.2, ULift.up x, hx, fun l k hk hl =>
      p1kt_w_N (haut := p1hmZ_haut) (okN _ hD).2.1.fit h B.N_h1 (p1hi_sub_N B h) B.CN.hδ hk x h0 hl⟩
  | trip =>
    obtain ⟨TT, -, okT, covT⟩ := p1hi_countable_trip B.CT B.T_hle B.T_hσ B.T_hE B.T_h1
      isCutoff_stdCutoff qT
    obtain ⟨D, hD, h, x, h0, hx⟩ := covT ht
    exact ⟨.T D h (okT _ hD).2.1 (okT _ hD).2.2, ULift.up x, hx, fun l k hk hl =>
      p1kt_w_T (okT _ hD).2.1.fit B.T_hle B.T_hE h B.T_h1 p1hmZ_haut (p1hi_sub_T B h) hk x h0 hl⟩
  | chain s =>
    obtain ⟨TC, -, okC, covC⟩ := p1hi_countable_chain B.CC B.C_hL B.C_hσ isCutoff_stdCutoff qC
    obtain ⟨D, hD, h, x, -, h0, hx⟩ := covC ht
    exact ⟨.C D h (okC _ hD).2.1 (okC _ hD).2.2.1 (okC _ hD).2.2.2, ULift.up x, hx, fun l k hk hl =>
      p1kt_w_C (okC _ hD).2.2.1.fit h p1hmZ_haut (p1hi_sub_C B h) hk x h0 hl⟩

end Zero

/-! ## 3. All points of all charts -/

section All

variable {B : P1hiBase} {Q : P1hiExt B}

/-- The vectors over a point of level `m`. -/
theorem p1kt_wfam (hQ : P1kcNk Q) (hL : P1keLoc B Q) {m k : ℕ} (hk : k ≤ m + 1) (i : P1hiIdx B Q)
    (x : (p1hiFam i).O) (hx : x ∈ (p1hiFam i).P.levelSet m) :
    P1ktWp (p1keBd i).toB k (p1mob8CT.δ k) m x := by
  obtain ⟨j, y, ⟨f⟩, hy⟩ := p1kt_wrep B Q ((p1hiFam i).obj x)
  exact p1kt_wp_loc (hL i j x y ⟨f⟩) hk (hy m k hk ((p1kt_fam_level hQ m j y).2
    ((p1ktCls_iso f).1 ((p1kt_fam_level hQ m i x).1 hx))))

/-- **The double filtration of the bundle charts.**  Let `i` be a chart of the family, `κ` a vector
of the bundle `K_i → O_i` over `x = p(κ)`, with any gluing parameters, which represents the form `ζ` of
class `(2, δ₀)` along the map `Ψ_i(x)`, and `k ≤ m + 1`.  Then `κ` lies in level `(m, k)` if and only if
the map is of class `(3 + m, δ_m)` and `ζ` is of class `(2 + k, δ_k)`. -/
theorem p1kt_wfam_level (hQ : P1kcNk Q) (hL : P1keLoc B Q) {m k : ℕ} (hk : k ≤ m + 1)
    (i : P1hiIdx B Q) (κ : (p1keBd i).toB.K)
    (ζ : Form E2 ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)).dom)
    (hζ : P1WiClass _ ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)).u p1zfd ζ)
    (hr : (p1keBd i).toB.Rep κ ζ) :
    κ ∈ (p1keBd i).toB.B.doubleLevel m k ↔
      p1ktCls m ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)) ∧
        P1ktForm (2 + k) _ ((p1keBd i).toB.ob ((p1keBd i).toB.p κ)).u (p1mob8CT.δ k) ζ := by
  have h1 := p1kt_fam_level hQ m i ((p1keBd i).toB.p κ)
  constructor
  · intro h
    have h2 : (p1keBd i).toB.p κ ∈ (p1hiFam i).P.levelSet m := p1kt_dl_base hk h
    exact ⟨h1.1 h2, (p1kt_wfam hQ hL hk i _ h2 κ rfl ζ hζ hr).1 h⟩
  · rintro ⟨h, h'⟩
    exact (p1kt_wfam hQ hL hk i _ (h1.2 h) κ rfl ζ hζ hr).2 h'

end All

/-! ## 4. The points of the bundle over the space of objects -/

section Glue

variable {d : ℝ} {C : GCT.{1}} {ι : Type} (Ψ : ι → C.LocalUniformizer)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  (D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)) (mp : C.Obj → StableMap omS2 3 3 d)
  (Rep : ∀ i (k : (D i).K), Form E2 (mp ((Ψ i).obj ((D i).p k))).dom → Prop)
  (hob : ∀ i x j y, MBRel Ψ i x j y ↔
    Nonempty ((mp ((Ψ i).obj x)).Iso (mp ((Ψ j).obj y))))
  (hgood : ∀ i, (p1zbU Ψ D (p1khOb Ψ mp) Rep i).Good)
  (hL : ∀ i j, P1zbLoc (p1zbU Ψ D (p1khOb Ψ mp) Rep i) (p1zbU Ψ D (p1khOb Ψ mp) Rep j))
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)

local notation "TT" => p1zbT (Ψ := Ψ) (D := D) (ob := p1khOb Ψ mp) (Rep := Rep) hob hgood hL

variable {Ψ D mp Rep}

/-- **The vectors of the bundle charts which give the point `[α, v]`**: if `v` represents `ξ` and the
vector `κ` of the chart `i` gives the same point of `W`, then `κ` represents `ξ ∘ Tf⁻¹` for an
isomorphism `f` of `α` with the object under `κ`. -/
theorem p1kt_pt_rep {α : C.Obj} {v : P1khFibre (D := D) hcov α} {ξ : Form E2 (mp α).dom}
    (hv : P1khRepAt hob hgood hL hcov α v ξ) {i : ι} {κ : (D i).K}
    (h : (mbMu hcov (TT)).groupoid.π (mbObj hcov (TT) i κ) = p1khPt hob hgood hL hcov α v) :
    ∃ f : (mp α).Iso (mp ((Ψ i).obj ((D i).p κ))), Rep i κ (f.symm.φ.pullbackForm ξ) := by
  have h0 := (p1kh_w_iff hob hgood hL hcov _ _ _ _).1 h
  obtain ⟨f⟩ := (p1kh_z_iff hob hcov _ _).1 h0.1.symm
  refine ⟨f, ?_⟩
  have h1 := hv.all hob hgood hL hcov i ((D i).p κ) f
  have h2 := mbVal_eq_of_π_eq hcov (TT) h i ((D i).p κ) rfl
  have hr : MBRel Ψ i ((D i).p κ) i ((D i).p κ) := rfl
  rw [mbVal_mbObj' hcov (TT) rfl i _ hr, (TT).T_self] at h2
  have h3 : p1khR Ψ D mp Rep i ((D i).p κ) ((D i).fiber _ ⟨κ, rfl⟩) (f.symm.φ.pullbackForm ξ) :=
    h2 ▸ h1
  unfold p1khR at h3
  rw [ContinuousLinearEquiv.symm_apply_apply] at h3
  exact (p1hpRep_iff (hgood i) κ _).1 h3

/-- **Every point `[α, v]` is given by a vector of a bundle chart.** -/
theorem p1kt_pt_exists {α : C.Obj} {v : P1khFibre (D := D) hcov α} {ξ : Form E2 (mp α).dom}
    (hv : P1khRepAt hob hgood hL hcov α v ξ) :
    ∃ (i : ι) (κ : (D i).K),
      (mbMu hcov (TT)).groupoid.π (mbObj hcov (TT) i κ) = p1khPt hob hgood hL hcov α v := by
  obtain ⟨i, x, f, -⟩ := hv
  let w := ((D i).fiber x).symm (mbVal hcov (TT) i x ⟨α, v⟩)
  have hz : C.toGroupoidStr.π ((Ψ i).obj x) = C.toGroupoidStr.π α :=
    (p1kh_z_iff hob hcov _ _).2 ⟨f.symm⟩
  refine ⟨i, w.1, ?_⟩
  rw [mbObj_of_eq hcov (TT) w.2]
  refine (p1kh_w_iff hob hgood hL hcov _ _ _ _).2 ⟨hz, ?_⟩
  have e : (D i).fiber x ⟨w.1, w.2⟩ = mbVal hcov (TT) i x ⟨α, v⟩ :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  rw [e]
  have r1 : MBRel Ψ (mbH hcov α) (mbQ hcov α) i x := by unfold MBRel; rw [mbQ_spec]; exact hz.symm
  have r2 : MBRel Ψ i x (mbH hcov ((Ψ i).obj x)) (mbQ hcov ((Ψ i).obj x)) := by
    unfold MBRel; rw [mbQ_spec]
  have r3 := mb_rel_H hcov hz
  change (TT).T _ _ _ _ ((TT).T _ _ _ _ ((TT).T _ _ _ _ v)) = v
  rw [(TT).T_comp _ _ _ _ _ _ r1 r2, (TT).T_comp _ _ _ _ _ _ (r1.trans r2) r3, (TT).T_self]

end Glue

/-! ## 5. The levels of `W` -/

section Whole

variable {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)

/-- **The point of `W` given by a vector `κ` of the bundle chart `K_i → O_i`** of the shrunk family. -/
abbrev p1ktWPt (i : T.Idx) (κ : (p1hmZA h T i).D.K) : P1khTot h T :=
  (mbMu (p1kh_hcov h T) (p1khGl h T)).groupoid.π (mbObj (p1kh_hcov h T) (p1khGl h T) i κ)

/-- **Level `(m, k)` of `W`**: the points which are given by a vector of `(K_i)_{m,k}` in some bundle
chart. -/
def P1ktWLevel (m k : ℕ) (z : P1khTot h T) : Prop :=
  ∃ (i : T.Idx) (κ : (p1hmZA h T i).D.K), κ ∈ (p1hmZA h T i).D.B.doubleLevel m k ∧
    p1ktWPt h T i κ = z

end Whole

section Lev

variable {B : P1hiBase} {Q : P1hiExt B} (h : P1hmZH (p1hiFam (B := B) (Q := Q)) p1keBd (6 : ℕ))
  (T : P1hmShr (p1hiFam (B := B) (Q := Q)))

/-- **The double filtration of the shrunk bundle charts.** -/
theorem p1kt_wshr_level (hQ : P1kcNk Q) (hL : P1keLoc B Q) {m k : ℕ} (hk : k ≤ m + 1) (i : T.Idx)
    (κ : (p1hmZA h T i).toB.K)
    (ζ : Form E2 ((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p κ)).dom)
    (hζ : P1WiClass _ ((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p κ)).u p1zfd ζ)
    (hr : (p1hmZA h T i).toB.Rep κ ζ) :
    κ ∈ (p1hmZA h T i).toB.B.doubleLevel m k ↔
      p1ktCls m ((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p κ)) ∧
        P1ktForm (2 + k) _ ((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p κ)).u (p1mob8CT.δ k) ζ := by
  have h1 := p1kt_shr_level hQ T m i ((p1hmZA h T i).toB.p κ)
  have h2 : ∀ x : (p1hmZA h T i).toB.O, p1ktCls m ((p1hmZA h T i).toB.ob x) →
      P1ktWp (p1hmZA h T i).toB k (p1mob8CT.δ k) m x := fun x hx =>
    p1kt_wp_loc (p1hmBR_locAt (A := (p1keBd i.1).toB) (T.V i.1) (T.isOpen i.1) (h.ok i.1).good x) hk
      (p1kt_wfam hQ hL hk i.1 x.1 ((p1kt_fam_level hQ m i.1 x.1).2 hx))
  constructor
  · intro hd
    have h0 : (p1hmZA h T i).toB.p κ ∈ (p1hmZA h T i).toB.P.levelSet m :=
      p1kt_dl_base (P := (p1hmZA h T i).toB.p) (B := (p1hmZA h T i).toB.B) hk hd
    have h3 := h1.1 h0
    exact ⟨h3, (h2 _ h3 κ rfl ζ hζ hr).1 hd⟩
  · rintro ⟨h3, h4⟩
    exact (h2 _ h3 κ rfl ζ hζ hr).2 h4

/-- **The levels of `W`.**  Let `v ∈ W_α` represent the form `ξ` of class `(2, δ₀)` along `α` and
`k ≤ m + 1`.  The point `[α, v]` lies in level `(m, k)` of `W` if and only if `α` is of class
`(3 + m, δ_m)` and `ξ` is of class `(2 + k, δ_k)`. -/
theorem p1kt_wtot_level (hQ : P1kcNk Q) (hL : P1keLoc B Q) {m k : ℕ} (hk : k ≤ m + 1)
    (α : P1khObj h T) (v : p1khV h T α) (ξ : p1wiFib α.1) (hv : P1khRepr h T α v ξ.1) :
    P1ktWLevel h T m k (p1khTotPt h T α v) ↔
      p1ktCls m α.1 ∧ P1ktForm (2 + k) α.1.dom α.1.u (p1mob8CT.δ k) ξ.1 := by
  have hg := fun i => (p1hmZA_ok h T i).good
  have HS : ∀ i, P1khCls (p1zbU (p1khLU h T) (fun i => (p1hmZA h T i).D)
      (p1khOb (p1khLU h T) fun α => α.1) (fun i => (p1hmZA h T i).Rep) i) :=
    p1kh_cls_shr h T p1khBd_cls
  have hξ : P1WiClass α.1.dom α.1.u p1zfd ξ.1 := (p1kh_mem_fib (p1kh_hcov h T) HS α ξ.1).1 ξ.2
  have key : ∀ (i : T.Idx) (κ : (p1hmZA h T i).D.K), p1ktWPt h T i κ = p1khTotPt h T α v →
      (κ ∈ (p1hmZA h T i).D.B.doubleLevel m k ↔
        p1ktCls m α.1 ∧ P1ktForm (2 + k) α.1.dom α.1.u (p1mob8CT.δ k) ξ.1) := by
    intro i κ e
    obtain ⟨f, hf⟩ := p1kt_pt_rep (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) hv e
    refine (p1kt_wshr_level h T hQ hL hk i κ _ (hξ.iso f) hf).trans (and_congr ?_ ?_)
    · exact (p1ktCls_iso f).symm
    · exact p1kt_form_iso (by omega) f
  constructor
  · rintro ⟨i, κ, hκ, e⟩
    exact (key i κ e).1 hκ
  · intro H
    obtain ⟨i, κ, e⟩ := p1kt_pt_exists (p1kh_hob h T) hg (p1hmZA_loc h T) (p1kh_hcov h T) hv
    exact ⟨i, κ, (key i κ e).2 H, e⟩

end Lev

end GWMemoir

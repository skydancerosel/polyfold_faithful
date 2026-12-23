import GWMemoir.P1Zb1

/-!
# The charts of one family are locally comparable as bundle charts with forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.39 (p. 98), for
families `P1GData2` of charts at stable maps of genus `0` with three marked points in `S²`.

* `p1zbOf R i`: the bundle chart with forms of a chart `i` of a family with bundle data `B`, section
  `g` and realisation `R`; `p1zbOf_good`; `p1zb_ofSec`: the vector `g(x)` represents `∂̄_J`;
* **`p1zb_loc_coord`**: coordinate data (`MBCoordData`) whose coordinate maps are the pull-back of
  forms give the comparison of two charts;
* **`p1zb_loc_fam`**: all pairs of charts of a family with the local pull-backs of forms
  `P1Bz8LocW` are comparable.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

section Gen

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x} (R : P1Bz7Real D In h322 B g)

local notation "ΨB" => p1gbΨ D In h322

/-- **The bundle chart with forms of the chart `i`.** -/
def p1zbOf (i : P1GIdx nN nT nC) : P1zbB D.d where
  O := (p1gbΨ D In h322 i).O
  P := (p1gbΨ D In h322 i).P
  ob := p1bz7Ob D i
  K := (B i).K
  p := (B i).p
  B := (B i).B
  Rep k ξ := R.Rep i ((B i).p k) ((B i).fiber _ ⟨k, rfl⟩) ξ

variable {R}

lemma p1zb_rep_of {i : P1GIdx nN nT nC} {α : StableMap omS2 3 3 D.d} {k : (B i).K}
    {y : (ΨB i).O} (h : (B i).p k = y) (ξ : Form E2 α.dom)
    (H : ∀ f : α.Iso (p1bz7Ob D i y), R.Rep i y ((B i).fiber y ⟨k, h⟩) (f.symm.φ.pullbackForm ξ))
    (f : α.Iso (p1bz7Ob D i ((B i).p k))) :
    R.Rep i ((B i).p k) ((B i).fiber _ ⟨k, rfl⟩) (f.symm.φ.pullbackForm ξ) := by
  subst h; exact H f

lemma p1zb_rep_of' {i : P1GIdx nN nT nC} {α : StableMap omS2 3 3 D.d} {k : (B i).K}
    {y : (ΨB i).O} (h : (B i).p k = y) (Q : Form E2 α.dom → Prop)
    (H : ∀ (f : α.Iso (p1bz7Ob D i y)) ξ, R.Rep i y ((B i).fiber y ⟨k, h⟩) ξ →
      Q (f.φ.pullbackForm ξ)) (f : α.Iso (p1bz7Ob D i ((B i).p k))) (ξ)
    (hξ : R.Rep i ((B i).p k) ((B i).fiber _ ⟨k, rfl⟩) ξ) : Q (f.φ.pullbackForm ξ) := by
  subst h; exact H f ξ hξ

/-- **The conditions hold.** -/
theorem p1zbOf_good (i : P1GIdx nN nT nC) : (p1zbOf R i).Good where
  ex k := R.ex i _ _
  uniq k k' h f ξ h1 h2 := by
    have key : ∀ (y : (ΨB i).O) (e : (B i).p k' = y) (f : (p1bz7Ob D i y).Iso
        (p1bz7Ob D i ((B i).p k'))) (ξ : Form E2 (p1bz7Ob D i y).dom) (v : (B i).rep.L y),
        R.Rep i y v ξ → R.Rep i _ ((B i).fiber _ ⟨k', rfl⟩) (f.symm.φ.pullbackForm ξ) →
        (v : F i) = (B i).ι k' := by
      rintro _ rfl f ξ v h1 h2
      obtain rfl := p1g2_haut D _ (p1g2Psi D i |>.obj _).2 f
      have e : (StableMap.Iso.refl (p1bz7Ob D i ((B i).p k'))).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      have h3 := R.uniq i _ _ _ _ h1 (e ▸ h2)
      exact congrArg Subtype.val h3
    exact (B i).ext h (key _ h.symm f ξ _ h1 h2)
  rigid x f := p1g2_haut D _ (p1g2Psi D i |>.obj x).2 f
  inj x y h := mb_eq_of_rel (p1gb_hG D In h322 i) ((p1bt_rel_iff (In := In) (h322 := h322) x y).2 h)

/-- **The vector `g_i(x)` represents `∂̄_J`.** -/
theorem p1zb_ofSec (i : P1GIdx nN nT nC) (x : (ΨB i).O) :
    (p1zbOf R i).p ((B i).lift x (g i x)) = x ∧
      (p1zbOf R i).Rep ((B i).lift x (g i x))
        (((p1zbOf R i).ob ((p1zbOf R i).p ((B i).lift x (g i x)))).dbar jStd) := by
  have h := (B i).p_lift x (g i x)
  refine ⟨h, ?_⟩
  have key : ∀ (k : (B i).K) (e : (B i).p k = x), (B i).fiber x ⟨k, e⟩ = g i x →
      R.Rep i ((B i).p k) ((B i).fiber _ ⟨k, rfl⟩) ((p1bz7Ob D i ((B i).p k)).dbar jStd) := by
    rintro k rfl e
    rw [e]
    exact R.sec i _
  exact key _ h (gwIsoBun_fiber_lift (B i) x (g i x))

variable {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] W}
  {r : ∀ i (x : (p1gbΨ D In h322 i).O), W →L[ℝ] (B i).rep.L x}
  (hre : ∀ i x v, r i x (e i x v) = v)
  (hproj : ∀ i x j y, MBRel (p1gbΨ D In h322) i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)
  (hcd : ∀ i j (x : (p1gbΨ D In h322 i).O) (y : (p1gbΨ D In h322 j).O),
      MBRel (p1gbΨ D In h322) i x j y → MBCoordData e r i j x)
  (hgeo : ∀ {i j} {x : (p1gbΨ D In h322 i).O} {y : (p1gbΨ D In h322 j).O},
      MBRel (p1gbΨ D In h322) i x j y → R.Geo x y fun v => r j y (e i x v))

include hre hproj hcd hgeo in
/-- **The comparison of two charts from coordinate data** whose coordinate maps are the pull-back
of forms. -/
theorem p1zb_loc_coord (i j : P1GIdx nN nT nC) : P1zbLoc (p1zbOf R i) (p1zbOf R j) := by
  intro q q' hi
  have hqq : MBRel (ΨB) i q j q' := (p1bt_rel_iff q q').2 hi
  obtain ⟨V, V', θ, hV, hq, hrel, hl⟩ := hcd i j q q' hqq
  have key : ∀ x : (ΨB i).O, ∃ t : (B i).p ⁻¹' {x} →L[ℝ] (B j).p ⁻¹' {θ x},
      ∀ k, (t k : (B j).K) = mbCoordMap e r i j θ k := fun x =>
    let a : (B i).p ⁻¹' {x} →L[ℝ] (B i).rep.L x := (B i).fiber x
    let b : (B j).rep.L (θ x) →L[ℝ] (B j).p ⁻¹' {θ x} := ((B j).fiber (θ x)).symm
    ⟨b.comp (((r j (θ x)).comp (e i x)).comp a),
      fun k => (mbCoordMap_eq (e := e) (r := r) (j := j) θ k.1 k.2 rfl).symm⟩
  refine ⟨V, V', θ, mbCoordMap e r i j θ, hq,
    mb_eq_of_rel (p1gb_hG D In h322 j) ((hrel q hq).symm.trans hqq), hl,
    fun x hx => (p1bt_rel_iff x (θ x)).1 (hrel x hx), fun x _ => key x, fun k hk f => ?_⟩
  · have hr := hrel ((B i).p k) hk
    have hp : (B j).p (mbCoordMap e r i j θ k) = θ ((B i).p k) := p_mbCoordMap θ k
    set v := (B i).fiber _ ⟨k, rfl⟩ with hv
    have hf : (B j).fiber (θ ((B i).p k)) ⟨mbCoordMap e r i j θ k, hp⟩ = r j _ (e i _ v) :=
      gwIsoBun_fiber_lift (B j) _ _
    refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · refine p1zb_rep_of hp ξ (fun f' => ?_) f
      rw [hf]
      exact hgeo hr f' v ξ hξ
    · refine p1zb_rep_of' hp (fun ζ => R.Rep i ((B i).p k) v ζ) (fun f' ζ hζ => ?_) f ξ hξ
      rw [hf] at hζ
      have h := hgeo hr.symm f'.symm _ ζ hζ
      beta_reduce at h
      rw [hproj i _ j _ hr v, hre i _ v] at h
      exact h

end Gen

/-! ## 2. One family -/

section Fam

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

/-- **The bundle charts with forms of a family** with its fits. -/
abbrev p1zbCh (i : P1GIdx nN nT nC) : P1zbB D.d := p1zbOf (p1byReal CF In h322 hrN hrT hrC) i

set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **All pairs of charts of one family are comparable**, from the local pull-backs of forms
between its nodal charts. -/
theorem p1zb_loc_fam (HL : P1Bz8LocW CF In h322 hrN hrT hrC (p1byReal CF In h322 hrN hrT hrC))
    (i j : P1GIdx nN nT nC) :
    P1zbLoc (p1zbCh CF In h322 hrN hrT hrC i) (p1zbCh CF In h322 hrN hrT hrC j) := by
  obtain ⟨H, HG⟩ := p1bv_exists_data_all CF In h322 hrC hrN hrT
  have HF := p1bt3_fib (CW)
  have HZ := p1bz7_zero (p1bz8Coc HL)
  have HO := p1bt7_offFib (p1bz8_off HF HG HL)
  exact p1zb_loc_coord (p1bu1_hre HF HZ) (p1bu1_hproj HF HZ)
    (p1bt_coordData (p1bu1_hre HF HZ) (p1bu1_hproj HF HZ) (p1bt_hN HF) (p1bt_off HO))
    (fun h => p1bz8_coord_geo HF HG HL h) i j

end Fam

end GWMemoir

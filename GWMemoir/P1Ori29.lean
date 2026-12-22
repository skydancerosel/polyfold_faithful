import GWMemoir.P1Ori27
import GWMemoir.Reparam255Core

/-!
# Norm continuity of the operators `C_ξ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1) (p. 118),
for the smooth chart of `Z_{0,3}(ℙ¹, [ℙ¹])`.

The isomorphisms `C_ξ` of `P1Ori25` are multiplications by matrix functions, whose coefficients in
the disc charts depend smoothly on a parameter `s` when `ξ` runs through `β(s) ξ₀`.  So
`s ↦ C_{β(s) ξ₀}` is continuous in the operator norm; the complex linear operators
`D f_id(0) ∘ C_ξ` depend continuously on `s` as operators.

* **`p1ok_op_small`**: for `b(p, x)` jointly smooth and zero off the compact set of the discs, the
  multiplications by `b(p, ·)` and `b(p₀, ·)` on `H^{k,d}` are close for `p` near `p₀`
  (`Reparam255.rp255_norm_op_le`);
* `p1okB`, `p1okB_smooth`: the coefficients of `C_{β(s) ξ₀}`;
* `p1ok_mulSec_sub`: multiplications with close coefficients are close;
* **`p1okC_norm_cont`**: `‖C_{β(s) ξ₀} − C_{β(s₀) ξ₀}‖ ≤ ε` for `s` near `s₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.ChartChange GWMemoir.Reparam255

noncomputable section

namespace GWMemoir

/-! ## 1. Small coefficients -/

section Coef

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem p1ok_pstep_zero (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ) (p₀ : P) :
    ∀ L : List (PTerm P), (∀ T ∈ L, ∀ x, T.1 (p₀, x) = 0) →
      ∀ T ∈ rp255_pstep Ψ w L, ∀ x, T.1 (p₀, x) = 0
  | [], _, T, hT, _ => by simp [rp255_pstep] at hT
  | T₁ :: L, h, T, hT, x => by
    have h1 := h T₁ (List.mem_cons_self ..)
    simp only [rp255_pstep, List.mem_cons] at hT
    rcases hT with rfl | rfl | rfl | hT
    · change fderiv ℝ (fun y => T₁.1 (p₀, y)) x w = 0
      rw [show (fun y => T₁.1 (p₀, y)) = fun _ => (0 : ℝ) from funext h1]
      simp
    · change T₁.1 (p₀, x) * _ = 0
      rw [h1, zero_mul]
    · change T₁.1 (p₀, x) * _ = 0
      rw [h1, zero_mul]
    · exact p1ok_pstep_zero Ψ w p₀ L (fun T' h' => h T' (List.mem_cons_of_mem _ h')) T hT x

theorem p1ok_iter_zero (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ) (p₀ : P) (n : ℕ)
    (L : List (PTerm P)) (h : ∀ T ∈ L, ∀ x, T.1 (p₀, x) = 0) :
    ∀ T ∈ (rp255_pstep Ψ w)^[n] L, ∀ x, T.1 (p₀, x) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact p1ok_pstep_zero Ψ w p₀ _ ih

/-- **Small coefficients give small operators**: for `b : P × ℝ² → ℝ` smooth, zero off the compact
set of the discs, the multiplications by `b(p, ·)` and `b(p₀, ·)` differ by at most `ε` in the
operator norm of `H^{k,d} → H^{k,d'}`, for `p` near `p₀`. -/
theorem p1ok_op_small {b : P × (ℝ × ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbK : ∀ z : P × (ℝ × ℝ), z.2 ∉ idCC.K → b z = 0) (p₀ : P) (k : ℕ) {d d' : ℝ} (hd : 0 ≤ d)
    (hd' : 0 ≤ d') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ (ha : ContDiff ℝ ∞ fun x => b (p, x) - b (p₀, x))
      (haK : tsupport (fun x => b (p, x) - b (p₀, x)) ⊆ idCC.K),
      ‖ChartChange.op idCC k hd ha haK hd'‖ ≤ ε := by
  set c : P × (ℝ × ℝ) → ℝ := fun z => b z - b (p₀, z.2) with hc
  have hcs : ContDiff ℝ ∞ c := hb.sub (hb.comp (contDiff_const.prodMk contDiff_snd))
  have hyp : rp255_Hyp idCC.K univ c (Prod.snd : P × (ℝ × ℝ) → ℝ × ℝ) :=
    ⟨isOpen_univ, hcs, fun z hz => by
      rw [hc]; simp only [hbK z hz, hbK (p₀, z.2) hz, sub_zero], contDiff_snd,
      fun _ _ => ⟨idCC.smooth, idCC.injOn, idCC.det_ne, idCC.mapsTo⟩⟩
  have hK := idCC.isCompact
  set n : ℕ := ∑ α : CylinderSobolev.idx k,
    (rp255_pterms Prod.snd (rp255_pL0 c) α.1.1 α.1.2).length with hn
  set M : ℝ := (Fintype.card (CylinderSobolev.idx k)) * n * rp255_κ 1 with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (rp255_κ_nonneg 1)
  set η := ε / (M + 1) with hη
  have hη0 : 0 < η := by positivity
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ α : CylinderSobolev.idx k,
      ∀ T ∈ rp255_pwtL d' (rp255_pterms Prod.snd (rp255_pL0 c) α.1.1 α.1.2), ∀ x,
        |T.1 (p, x)| ≤ η := by
    refine eventually_all.2 fun α => ?_
    have hg := (hyp.pgood hK α.1.1 α.1.2).pcont.pwtL d'
    have h0 : ∀ T ∈ rp255_pwtL d' (rp255_pterms Prod.snd (rp255_pL0 c) α.1.1 α.1.2), ∀ x,
        T.1 (p₀, x) = 0 := by
      intro T hT x
      obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT
      have := p1ok_iter_zero Prod.snd (1, 0) p₀ α.1.1 _
        (p1ok_iter_zero Prod.snd (0, 1) p₀ α.1.2 (rp255_pL0 c) (fun T hT x => by
          rw [rp255_pL0, List.mem_singleton] at hT
          subst hT
          exact sub_self _)) T₀ hT₀ x
      change wt d' x * T₀.1 (p₀, x) = 0
      rw [this, mul_zero]
    have key : ∀ L : List (PTerm P), (∀ T ∈ L, Continuous T.1 ∧
        ∀ z : P × (ℝ × ℝ), z.2 ∉ idCC.K → T.1 z = 0) → (∀ T ∈ L, ∀ x, T.1 (p₀, x) = 0) →
        ∀ᶠ p in 𝓝 p₀, ∀ T ∈ L, ∀ x, |T.1 (p, x)| ≤ η := by
      intro L
      induction L with
      | nil => exact fun _ _ => Eventually.of_forall fun p T hT => by simp at hT
      | cons T L ih =>
        intro h h'
        have hT := h T (List.mem_cons_self ..)
        filter_upwards [ih (fun T' h1 => h T' (List.mem_cons_of_mem _ h1))
          (fun T' h1 => h' T' (List.mem_cons_of_mem _ h1)),
          rp255_eventually_unif hK hT.1 hT.2 p₀ hη0] with p hp hp' T' hT' x
        rcases List.mem_cons.1 hT' with rfl | hT'
        · have := hp' x
          rwa [h' _ (List.mem_cons_self ..), sub_zero] at this
        · exact hp T' hT' x
    exact key _ hg h0
  filter_upwards [h1] with p hp ha haK
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun u => ?_
  have h2 := rp255_norm_op_le (hδ := hd) idCC one_pos (fun x _ => ?_) ha haK hd' hη0.le
    (N := n) (B := η) ?_ ?_ u
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    have e : (Fintype.card (CylinderSobolev.idx k) : ℝ) * n * η * rp255_κ 1 = M * η := by
      rw [hM]; ring
    rw [e, hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · change (1 : ℝ) ≤ |(fderiv ℝ id x).det|
    rw [fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
  · intro α T hT x
    have hT' : T ∈ (rp255_pwtL d' (rp255_pterms Prod.snd (rp255_pL0 c) α.1.1 α.1.2)).map
        (rp255_spec p) := by
      rw [rp255_map_spec_pwtL, rp255_map_spec_pterms, rp255_map_spec_pL0]
      exact hT
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.1 hT'
    exact hp α T₀ hT₀ x
  · intro α
    have e : (terms idCC.ψ (L0 fun x => b (p, x) - b (p₀, x)) α.1.1 α.1.2) =
        (rp255_pterms Prod.snd (rp255_pL0 c) α.1.1 α.1.2).map (rp255_spec p) := by
      rw [rp255_map_spec_pterms, rp255_map_spec_pL0]
      rfl
    rw [e, List.length_map]
    exact Finset.single_le_sum
      (f := fun α : CylinderSobolev.idx k =>
        (rp255_pterms Prod.snd (rp255_pL0 c) α.1.1 α.1.2).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)

end Coef

/-! ## 2. The coefficients of `C_{tξ}` -/

section Mat

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {η : Section E2 sphere3}

lemma p1ok_s2C_smul (z : S2) (t : ℝ) (η : Section E2 sphere3) (x : E2) :
    s2C z (t • η) x = t • s2C z η x :=
  (tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
    ((extChartAt 𝓘(ℝ, E2) z).symm x)).map_smul t (η ((extChartAt 𝓘(ℝ, E2) z).symm x))

/-- The coefficients of the multiplication by `s2KM (β(s) η)`. -/
def p1okB (A : SectionAtlas (E := E2) sphere3 ncMU) (β : ℝ → ℝ) (η : Section E2 sphere3)
    (i : Fin (s2AtlasC A).nd) (k l : Fin (Module.finrank ℝ C2)) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  mulCoef (s2AtlasC A) (s2KM (β z.1 • η)) i k l z.2

theorem p1okB_supp {β : ℝ → ℝ} (i k l) (z : ℝ × (ℝ × ℝ)) (hz : z.2 ∉ idCC.K) :
    p1okB A β η i k l z = 0 :=
  image_eq_zero_of_notMem_tsupport (f := mulCoef (s2AtlasC A) (s2KM (β z.1 • η)) i k l) fun h =>
    hz (tsupport_mulCoef (s2AtlasC A) _ i k l h)

/-- **The coefficients are smooth in `(s, p)`.** -/
theorem p1okB_smooth {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hη : ∀ z : S2, ContDiff ℝ ∞ (s2C z η))
    (hs : ∀ s, S2EtaSmall jStd (A := A) (β s • η)) (i k l) :
    ContDiff ℝ ∞ (p1okB A β η i k l) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s₀, p₀⟩ => ?_
  by_cases hp : p₀ ∈ tsupport chiP
  · have hpK : p₀ ∈ KP := tsupport_chiP hp
    set z : S2 := A.center i with hz
    set pl : ℝ × ℝ → E2 := sphere3.place (A.center i) (A.ε i) with hpl
    have hplc : ContDiff ℝ ∞ pl := contDiff_place _ _
    have hg : (pl p₀, s2C z (β s₀ • η) (pl p₀)) ∈ s2Good2 jStd z := (hs s₀ i p₀ hpK).1
    rw [p1ok_s2C_smul z (β s₀) η (pl p₀)] at hg
    let Y : ℝ × (ℝ × ℝ) → E2 × E2 := fun w => (pl w.2, β w.1 • s2C z η (pl w.2))
    have hY : ContDiff ℝ ∞ Y := (hplc.comp contDiff_snd).prodMk
      ((hβ.comp contDiff_fst).smul (((hη z).comp hplc).comp contDiff_snd))
    have hY0 : Y (s₀, p₀) ∈ s2Good2 jStd z := hg
    have h1 : ContDiffAt ℝ ∞ (fun w => Ring.inverse (s2Gam jStd z (Y w))) (s₀, p₀) :=
      ((contDiffOn_s2GamInv jStd z).contDiffAt (isOpen_s2Good.mem_nhds hY0.1)).comp
        (g := fun xc => Ring.inverse (s2Gam jStd z xc)) (s₀, p₀) hY.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun w => s2D2 z (Y w)) (s₀, p₀) :=
      ((contDiffOn_s2D2 z).contDiffAt ((isOpen_s2Dom z).mem_nhds (s2Good_sub jStd z hY0.1))).comp
        (g := s2D2 z) (s₀, p₀) hY.contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun w : ℝ × (ℝ × ℝ) => s2PsiC z (pl w.2) ∘L
        (Ring.inverse (s2Gam jStd z (Y w)) ∘L s2D2 z (Y w)) ∘L s2PsiInvC z (pl w.2)) (s₀, p₀) :=
      ((contDiff_s2PsiC z).comp (hplc.comp contDiff_snd)).contDiffAt.clm_comp
        ((h1.clm_comp h2).clm_comp
          ((contDiff_s2PsiInvC z).comp (hplc.comp contDiff_snd)).contDiffAt)
    have h4 : ContDiff ℝ ∞ fun w : ℝ × (ℝ × ℝ) =>
        P2 (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2) :=
      (contMDiff_iff_contDiff.1 ((isHoloProj_projK 2).smooth.comp
        (contMDiff_discPt sphere3_chartsOnto _ _))).comp contDiff_snd
    have h5 := (contDiff_chiP.comp contDiff_snd).contDiffAt.mul
      ((crdL k).contDiff.contDiffAt.comp (s₀, p₀) ((h3.add h4.contDiffAt).clm_apply
        (contDiffAt_const (c := Module.finBasis ℝ C2 l))))
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hY.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_s2Dom z).mem_nhds (s2Good_sub jStd z hY0.1))] with w hw
    have hdom : (pl w.2, s2C z (β w.1 • η) (pl w.2)) ∈ s2Dom z := by
      rw [p1ok_s2C_smul z (β w.1) η (pl w.2)]; exact hw
    have key := s2KM_chart (η := β w.1 • η) z hdom
    have e : s2KM (β w.1 • η) (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2) =
        s2PsiC z (pl w.2) ∘L (Ring.inverse (s2Gam jStd z (Y w)) ∘L s2D2 z (Y w)) ∘L
          s2PsiInvC z (pl w.2) +
        P2 (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2) := by
      refine congrArg (· + P2 (sphere3.discPt ((s2AtlasC A).center i) ((s2AtlasC A).ε i) w.2))
        (key.trans ?_)
      rw [s2CT, p1ok_s2C_smul z (β w.1) η (pl w.2)]
    change chiP w.2 * Jc (s2KM (β w.1 • η) _) k l = _
    rw [e]
    rfl
  · have h0 : p1okB A β η i k l =ᶠ[𝓝 (s₀, p₀)] fun _ => 0 := by
      have h1 : ∀ᶠ w : ℝ × (ℝ × ℝ) in 𝓝 (s₀, p₀), w.2 ∉ tsupport chiP :=
        (continuous_snd (X := ℝ) (Y := ℝ × ℝ)).continuousAt.preimage_mem_nhds
          ((isClosed_tsupport chiP).isOpen_compl.mem_nhds (show (s₀, p₀).2 ∈ (tsupport chiP)ᶜ from
            hp))
      filter_upwards [h1] with w hw
      change chiP w.2 * _ = 0
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

end Mat

/-! ## 3. Norm continuity of `C` -/

section Norm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- Multiplications by two matrix functions with close coefficients are close. -/
theorem p1ok_mulSec_sub {C₁ C₂ : sphere3.S → C2 →L[ℝ] C2} (h₁ : IsSmoothMat C₁)
    (h₂ : IsSmoothMat C₂) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i k l (ha : ContDiff ℝ ∞ fun x => mulCoef (s2AtlasC A) C₁ i k l x -
        mulCoef (s2AtlasC A) C₂ i k l x)
      (haK : tsupport (fun x => mulCoef (s2AtlasC A) C₁ i k l x -
        mulCoef (s2AtlasC A) C₂ i k l x) ⊆ idCC.K),
      ‖ChartChange.op idCC (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) ha haK
        (Neck.δ_nonneg δ h0 hmono 0)‖ ≤ ε)
    (v : (blocks (s2AtlasC A) δ h0 hmono) 0) :
    ‖mulSecL (s2AtlasC A) δ h0 hmono h₁ 0 v - mulSecL (s2AtlasC A) δ h0 hmono h₂ 0 v‖ ≤
      Fintype.card (Fin (Module.finrank ℝ C2)) * ε * ‖v‖ := by
  have hR : 0 ≤ Fintype.card (Fin (Module.finrank ℝ C2)) * ε * ‖v‖ := by positivity
  refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg hR).2 fun ik => ?_
    change ‖mulBlockL (s2AtlasC A) δ h0 hmono h₁ 0 ik v -
      mulBlockL (s2AtlasC A) δ h0 hmono h₂ 0 ik v‖ ≤ _
    rw [mulBlockL, mulBlockL, _root_.sum_apply, _root_.sum_apply, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ l ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ C2))), ‖((idCC.op (3 + 0)
        (Neck.δ_nonneg δ h0 hmono 0) (contDiff_mulCoef (s2AtlasC A) h₁ ik.1 ik.2 l)
        (tsupport_mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono 0)).comp
          (secProjL δ h0 hmono 0 (ik.1, l))) v - ((idCC.op (3 + 0)
        (Neck.δ_nonneg δ h0 hmono 0) (contDiff_mulCoef (s2AtlasC A) h₂ ik.1 ik.2 l)
        (tsupport_mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono 0)).comp
          (secProjL δ h0 hmono 0 (ik.1, l))) v‖ ≤ ε * ‖v‖ := by
      intro l _
      have c₁ := contDiff_mulCoef (s2AtlasC A) h₁ ik.1 ik.2 l
      have c₂ := contDiff_mulCoef (s2AtlasC A) h₂ ik.1 ik.2 l
      have t₁ := tsupport_mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l
      have t₂ := tsupport_mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l
      have c₃ := c₁.sub c₂
      have t₃ : tsupport (fun x => mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l x -
          mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x) ⊆ idCC.K :=
        (tsupport_sub _ _).trans (union_subset t₁ t₂)
      have c₄ : ContDiff ℝ ∞ fun x => (mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l x -
          mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x) + mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x :=
        c₃.add c₂
      have e₄ : (fun x => (mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l x -
          mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x) + mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x) =
            mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l := funext fun x => sub_add_cancel _ _
      have key : ∀ (b : ℝ × ℝ → ℝ) (_ : (fun x => (mulCoef (s2AtlasC A) C₁ ik.1 ik.2 l x -
          mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x) + mulCoef (s2AtlasC A) C₂ ik.1 ik.2 l x) = b)
          (cb : ContDiff ℝ ∞ b) (tb : tsupport b ⊆ idCC.K) (u : H (3 + 0) _),
          idCC.op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) cb tb (Neck.δ_nonneg δ h0 hmono 0) u =
            idCC.op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) c₃ t₃ (Neck.δ_nonneg δ h0 hmono 0) u +
            idCC.op (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) c₂ t₂ (Neck.δ_nonneg δ h0 hmono 0) u := by
        rintro _ rfl cb tb u
        exact rp255_op_add idCC c₃ t₃ c₂ t₂ cb tb _ u
      have e := key _ e₄ c₁ t₁ (secProjL δ h0 hmono 0 (ik.1, l) v)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      refine (congrArg norm (sub_eq_of_eq_add e)).trans_le ?_
      refine (ContinuousLinearMap.le_of_opNorm_le _ (h ik.1 ik.2 l c₃ t₃) _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hε
      exact (norm_le_pi_norm v.1 (ik.1, l)).trans (norm_fst_le v)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  · change ‖(0 : _) - 0‖ ≤ _
    rw [sub_zero, norm_zero]
    exact hR

end Norm

section CNorm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

theorem p1okEt_smul {x₀ x₁ : (s2SecSc hA δ h0 hmono) 0} (hx : x₀ ∈ (s2SecSc hA δ h0 hmono).smooth)
    (hx₁ : x₁ ∈ (s2SecSc hA δ h0 hmono).smooth) {t : ℝ} (e : x₁ = t • x₀) :
    p1okEt hA δ h0 hmono x₁ hx₁ = t • p1okEt hA δ h0 hmono x₀ hx := by
  rw [p1okEt_eq, p1okEt_eq, e, p1H0Sec_smul]

/-- **`s ↦ C_{β(s) ξ}` is continuous in the operator norm** on `H^{3,δ₀}_c`, for a smooth point `ξ`
and a smooth function `β` for which the points `β(s) ξ` lie in the ball of radius `s2EtaRad`. -/
theorem p1okC_norm_cont {x₀ : (s2SecSc hA δ h0 hmono) 0}
    (hx : x₀ ∈ (s2SecSc hA δ h0 hmono).smooth) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {X : ℝ → (s2SecSc hA δ h0 hmono) 0} (hX : ∀ s, X s = β s • x₀)
    (hXs : ∀ s, X s ∈ (s2SecSc hA δ h0 hmono).smooth) (hXn : ∀ s, ‖(X s).1‖ < s2EtaRad jStd A)
    (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ v, ‖p1okC hA δ h0 hmono (hXs s) (hXn s) 0 v -
      p1okC hA δ h0 hmono (hXs s₀) (hXn s₀) 0 v‖ ≤ ε * ‖v‖ := by
  have hη := p1okEt_smooth hA δ h0 hmono hx
  set η := p1okEt hA δ h0 hmono x₀ hx with hηd
  have hE : ∀ s, p1okEt hA δ h0 hmono (X s) (hXs s) = β s • η := fun s =>
    p1okEt_smul hA δ h0 hmono hx (hXs s) (hX s)
  have hsm : ∀ s, S2EtaSmall jStd (A := A) (β s • η) := fun s => by
    rw [← hE]; exact p1okEt_small hA δ h0 hmono (hXs s) (hXn s)
  set a := ‖((s2SSc hA δ h0 hmono) 0 : (secSc (s2AtlasC A) δ h0 hmono) 0 →L[ℝ] _)‖ with ha
  set b := ‖((s2TSc hA δ h0 hmono) 0 : (s2SecSc hA δ h0 hmono) 0 →L[ℝ] _)‖ with hb
  set c : ℝ := ((Fintype.card (Fin (Module.finrank ℝ C2)) : ℕ) : ℝ) with hc
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set ε' := ε / (a * c * b + 1) with hε'
  have hd : 0 < a * c * b + 1 := by positivity
  have hε'0 : 0 < ε' := div_pos hε hd
  have h1 : ∀ᶠ s in 𝓝 s₀, ∀ i k l, ∀
      (ha : ContDiff ℝ ∞ fun x => p1okB A β η i k l (s, x) - p1okB A β η i k l (s₀, x))
      (haK : tsupport (fun x => p1okB A β η i k l (s, x) - p1okB A β η i k l (s₀, x)) ⊆ idCC.K),
      ‖ChartChange.op idCC (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) ha haK
        (Neck.δ_nonneg δ h0 hmono 0)‖ ≤ ε' :=
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_all.2 fun l =>
      p1ok_op_small (p1okB_smooth hβ hη hsm i k l) (p1okB_supp i k l) s₀ (3 + 0) _ _ hε'0
  filter_upwards [h1] with s hs v
  have key : ∀ (η₁ η₂ : Section E2 sphere3) (e₁ : η₁ = β s • η) (e₂ : η₂ = β s₀ • η)
      (g₁ : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₁)) (g₂ : ∀ z : S2, ContDiff ℝ ∞ (s2C z η₂))
      (n₁ : S2EtaSmall jStd (A := A) η₁) (n₂ : S2EtaSmall jStd (A := A) η₂),
      ‖s2MIso hA δ h0 hmono g₁ n₁ 0 v - s2MIso hA δ h0 hmono g₂ n₂ 0 v‖ ≤ ε * ‖v‖ := by
    rintro _ _ rfl rfl g₁ g₂ n₁ n₂
    set w := (s2TSc hA δ h0 hmono) 0 v with hw
    have h2 := p1ok_mulSec_sub (A := A) δ h0 hmono (isSmoothMat_s2KM g₁ n₁)
      (isSmoothMat_s2KM g₂ n₂) hε'0.le (fun i k l ha haK => hs i k l ha haK) w.1
    have h3 : s2MIso hA δ h0 hmono g₁ n₁ 0 v - s2MIso hA δ h0 hmono g₂ n₂ 0 v =
        (s2SSc hA δ h0 hmono) 0 (mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₁ n₁)
          (isSmoothMat_s2KMi g₁ n₁) (s2KMi_s2KM n₁) (s2KM_s2KMi n₁) 0 w -
          mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₂ n₂)
          (isSmoothMat_s2KMi g₂ n₂) (s2KMi_s2KM n₂) (s2KM_s2KMi n₂) 0 w) := by
      rw [map_sub]; rfl
    rw [h3]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h4 : ‖w‖ ≤ b * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    have h5 : ‖mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₁ n₁)
          (isSmoothMat_s2KMi g₁ n₁) (s2KMi_s2KM n₁) (s2KM_s2KMi n₁) 0 w -
          mulSc (s2AtlasC A) δ h0 hmono (isSmoothMat_s2KM g₂ n₂)
          (isSmoothMat_s2KMi g₂ n₂) (s2KMi_s2KM n₂) (s2KM_s2KMi n₂) 0 w‖ ≤ c * ε' * ‖w‖ := h2
    have h6 : c * ε' * ‖w‖ ≤ c * ε' * (b * ‖v‖) :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg hc0 hε'0.le)
    refine (mul_le_mul_of_nonneg_left (h5.trans h6) ha0).trans ?_
    have h7 : a * (c * ε' * (b * ‖v‖)) = (a * c * b) * ε' * ‖v‖ := by ring
    have h8 : (a * c * b) * ε' ≤ ε := by
      rw [hε', mul_div_assoc', div_le_iff₀ hd]
      nlinarith
    rw [h7]
    exact mul_le_mul_of_nonneg_right h8 (norm_nonneg v)
  exact key _ _ (hE s) (hE s₀) _ _ _ _

end CNorm

end GWMemoir

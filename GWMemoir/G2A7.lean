import GWMemoir.G2A6

/-!
# The hat gluing of the gluing family on the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6), (4.18)
(pp. 103–117), at the self-node of `sphereNode` along `u ≡ 0` into `E`, on an atlas with
stereographic neck charts.

`R = φ(|a|) + 2` is the length of the glued cylinder, `λ_a = R + iϑ`, `b(s) = β(s - R/2)`.  For
the neck `j` a form `ξ` and a section `η` on `S²` are read in the coordinates of the neck; `d` is
the reading of `ξ - ∂̄η`.

* `g2a_neckRep`, `g2a_val_hat`, `g2a_val_com`: the representatives of the neck blocks of a section,
  of `⊕̂_{ρ(a)}(P_k y)` and of `β_a'(r⁺ - τr⁻)`.
* `g2a_zero_of_ae`: a continuous map of `(s, t)`, `1`-periodic in `t`, which is `0` almost
  everywhere on the cylinder is `0`.
* **`g2a_hat_identity`**: if `ξ` represents `T_a v` and `η = η_v`, then
  `⊕̂_a(ξ - ∂̄η) = ½ b' (F_η - F_η(· - λ_a))` for `-1 < s < R`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff stdCutoff)

local notation "st" => Real.smoothTransition

/-! ## 1. Continuous maps on the cylinder -/

section Ae

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous map of `(s, t)`, `1`-periodic in `t`, with coordinates `0` almost everywhere on
the cylinder is `0`. -/
theorem g2a_zero_of_ae {K : ℝ × ℝ → E} (hK : Continuous K)
    (hp : ∀ s t (n : ℤ), K (s, t + n) = K (s, t))
    (h : ∀ k : Fin (Module.finrank ℝ E), (fun x => crd k (K x)) =ᵐ[cyl] 0) (x : ℝ × ℝ) :
    K x = 0 := by
  have hin : ∀ s t, 0 < t → t < 1 → K (s, t) = 0 := by
    intro s t h1 h2
    refine gwIsoCmp_eq_of_crd fun k => ?_
    rw [map_zero]
    have hck : Continuous fun x => crd k (K x) := (crd k).continuous_of_finiteDimensional.comp hK
    exact eq_zero_of_ae_of_continuousAt (p₀ := (s, t)) h1 h2 hck.continuousAt (h k)
  obtain ⟨s, t⟩ := x
  have hcl : ∀ t' ∈ Icc (0 : ℝ) 1, K (s, t') = 0 := by
    have hF : Continuous fun t' : ℝ => K (s, t') := hK.comp (continuous_const.prodMk continuous_id)
    have := closure_minimal (s := Ioo (0 : ℝ) 1) (fun t' ht' => hin s t' ht'.1 ht'.2)
      (isClosed_eq hF continuous_const)
    rwa [closure_Ioo zero_ne_one] at this
  have e := hp s (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at e
  rw [e]
  exact hcl _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

end Ae

/-! ## 2. The cut-offs -/

section Cut

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ}

include hβ in
lemma g2a_dβ_zero {s : ℝ} (h : s < R / 2 - 1 ∨ R / 2 + 1 < s) : Neck.dβa β R s = 0 := by
  rw [← Neck.deriv_βa_eq]
  rcases h with h | h
  · have : (fun s => Neck.βa β R s) =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact Neck.βa_one hβ hy.le
    rw [this.deriv_eq, deriv_const]
  · have : (fun s => Neck.βa β R s) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact Neck.βa_zero hβ hy.le
    rw [this.deriv_eq, deriv_const]

include hβ in
lemma g2a_dβ_st (hR : 5 ≤ R) (s : ℝ) : Neck.dβa β R s * st s = Neck.dβa β R s := by
  rcases lt_or_ge s 1 with h | h
  · rw [g2a_dβ_zero hβ (Or.inl (by linarith)), zero_mul]
  · rw [Real.smoothTransition.one_of_one_le h, mul_one]

include hβ in
lemma g2a_dβ_st' (hR : 5 ≤ R) (s : ℝ) : Neck.dβa β R s * st (R - s) = Neck.dβa β R s := by
  rcases lt_or_ge (R - s) 1 with h | h
  · rw [g2a_dβ_zero hβ (Or.inr (by linarith)), zero_mul]
  · rw [Real.smoothTransition.one_of_one_le h, mul_one]

include hβ in
/-- `b(R - s) = 1 - b(s)`. -/
lemma g2a_β_symm (s : ℝ) : Neck.βa β R (R - s) = 1 - Neck.βa β R s := by
  have h := hβ.symm (s - R / 2)
  have e : R - s - R / 2 = -(s - R / 2) := by ring
  simp only [Neck.βa, e]
  linarith

include hβ in
/-- `b'(R - s) = b'(s)`. -/
lemma g2a_dβ_symm (s : ℝ) : Neck.dβa β R (R - s) = Neck.dβa β R s := by
  rw [← Neck.deriv_βa_eq]
  have h1 : deriv (fun y => Neck.βa β R (R - y)) s = -deriv (fun y => Neck.βa β R y) (R - s) :=
    deriv_comp_const_sub (f := fun y => Neck.βa β R y) R s
  have h2 : (fun y => Neck.βa β R (R - y)) = fun y => 1 - Neck.βa β R y :=
    funext (g2a_β_symm hβ)
  rw [h2, deriv_const_sub] at h1
  linarith

end Cut

/-! ## 3. The representatives of the neck blocks -/

section Block

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A)
  (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

open scoped Classical in
/-- A map on `S²` seen from the nodal point `y`: `f` at `e₂` and `f ∘ R` at `-e₂`. -/
def g2aGs (y : S2) (f : S2 → E) : S2 → E := if y = pt 2 then f else fun z => f (gwIso_R z)

lemma g2aGs_pt2 (f : S2 → E) : g2aGs (pt 2) f = f := by simp [g2aGs]

lemma g2aGs_neg2 (f : S2 → E) : g2aGs (-pt 2) f = fun z => f (gwIso_R z) := by
  simp [g2aGs, gwIsoCmp_pt2_ne.symm]

lemma g2aGs_R (f : S2 → E) :
    g2aGs (A.node (S.πn j)) f = fun z => g2aGs (A.node j) f (gwIso_R z) := by
  rw [S.node_π]
  rcases gwIsoIR_node j with hn | hn <;> rw [hn]
  · rw [gwIso_R_pt2, g2aGs_neg2, g2aGs_pt2]
  · rw [gwIso_R_neg_pt2, g2aGs_pt2, g2aGs_neg2]
    funext z
    simp only [gwIso_R_R]

/-- **The neck representatives of a section**: `β⁺(s) e_k*(F(s, t) - η(x_j))`. -/
theorem g2a_neckRep (hS : gwIso2_IsStd A) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E))
    (η : S2 → E) (p : ℝ × ℝ) :
    neckRep (X := sphereNode) A j k η p = st p.1 * (crd k (gwIsoCmp_Fp (g2aGs (A.node j) η) p) -
      crd k (η (A.node j))) := by
  have h0 : A.s0 j = 0 := (hS j).2
  have hp : η (sphereNode.polar (A.hol j) p) = gwIsoCmp_Fp (g2aGs (A.node j) η) p := by
    rcases gwIsoCmp_hol hS j with ⟨hh, hn⟩ | ⟨hh, hn⟩
    · rw [hn, g2aGs_pt2]
      exact congrArg (fun c => η (sphereNode.polar c p)) hh
    · rw [hn, g2aGs_neg2, gwIsoCmp_Fp, gwIsoCmp_R_P]
      exact (congrArg (fun c => η (sphereNode.polar c p)) hh).trans
        (congrArg η (gwIsoCmp_polar_sig p))
  simp only [neckRep, gwIso_tcc, neckConst, h0, add_zero]
  rw [show ((p.1, p.2) : ℝ × ℝ) = p from rfl]
  exact congrArg (fun e => st p.1 * (crd k e - crd k (η (A.node j)))) hp

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- The reflected coordinate and the periodicity. -/
lemma g2a_rfT {G : ℝ × ℝ → E} (hG : ∀ s t (n : ℤ), G (s, t + n) = G (s, t)) (R ϑ : ℝ)
    (x : ℝ × ℝ) : G (-(Neck.rfT R ϑ x)) = G (x.1 - R, x.2 - ϑ) := by
  obtain ⟨n, hn⟩ := Neck.rot_int x.2 ϑ
  have : -(Neck.rfT R ϑ x) = (x.1 - R, x.2 - ϑ + ((-n : ℤ) : ℝ)) := by
    ext
    · simp [Neck.rfT]
    · simp only [Neck.rfT, Prod.snd_neg, hn, Int.cast_neg]; ring
  rw [this, hG]

include ha0 ha in
lemma g2a_lam_eq : ((gwIsoG_lam a).re = glLength (gwIsoLen_rho a)) ∧
    (gwIsoG_lam a).im = glTwist (gwIsoLen_rho a) := by
  refine ⟨?_, ?_⟩
  · rw [gwIsoG_lam_re ha0 ha, gwIsoLen_glLength ha0]
  · rw [gwIsoLen_glTwist]; rfl

include hβ ha0 ha in
/-- **The representative of `⊕̂_{ρ(a)}(P_k y)`** for `y` representing the form `ξ`:
`e_k*(b β⁺(s) F(x) + (1 - b) β⁺(R - s) F(x - λ_a))`, `F` the reading of `ξ` at the neck `j`. -/
theorem g2a_val_hat (hS : gwIso2_IsStd A) (k : Fin (Module.finrank ℝ E))
    {ξ : Form E sphereNode} {y : (fibreBlocks A δ h0 hmono) 0} (hr : IsFormRep ξ y) :
    (H.val (ntHat δ h0 hmono hβ (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j (S.πn j)
      0 k y) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      Neck.βa β (glLength (gwIsoLen_rho a)) x.1 *
          (st x.1 * crd k (gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ)) x)) +
        (1 - Neck.βa β (glLength (gwIsoLen_rho a)) x.1) *
          (st (glLength (gwIsoLen_rho a) - x.1) *
            crd k (gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ)) (g2aTr a x))) := by
  set G := gwIsoCmp_Gn (A.node j) (gwIsoCmp_read ξ) with hG
  set R := glLength (gwIsoLen_rho a) with hRdef
  set ϑ := glTwist (gwIsoLen_rho a) with hϑ
  have hvj : (H.val (y.2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * crd k (gwIsoCmp_Fp G x) :=
    (hr.2 j k).trans (Eventually.of_forall fun x => gwIsoCmp_neckRep hS j k ξ x)
  have hvπ : (H.val (y.2 (S.πn j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * crd k (gwIsoCmp_Fp (gwIsoFHG_act G) x) :=
    (hr.2 (S.πn j) k).trans (Eventually.of_forall fun x => by
      rw [gwIsoCmp_neckRep hS (S.πn j) k ξ x, gwIsoCmp_Gn_R j S])
  have hw : (H.val (Neck.reflH R ϑ (y.2 (S.πn j, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (Neck.rfT R ϑ x).1 * crd k (gwIsoCmp_Fp (gwIsoFHG_act G) (Neck.rfT R ϑ x)) :=
    (Neck.val_reflH R ϑ _).trans
      ((Neck.measurePreserving_rfT R ϑ).quasiMeasurePreserving.ae_eq_comp hvπ)
  have h1 := gwIsoCmp_val_mulHL (Neck.m1 hβ R (2 + 0)) hvj
  have h2 := gwIsoCmp_val_mulHL (Neck.m2 hβ R (2 + 0)) (gwIsoCmp_val_neg hw)
  have e : ntHat δ h0 hmono hβ R ϑ j (S.πn j) 0 k y =
      Neck.mulHL _ (Neck.m1 hβ R (2 + 0)) (y.2 (j, k)) +
        Neck.mulHL _ (Neck.m2 hβ R (2 + 0)) (-Neck.reflH R ϑ (y.2 (S.πn j, k))) := by
    change Neck.mulHL _ (Neck.m1 hβ R (2 + 0)) (Neck.shH (-A.s0 j) 0 (y.2 (j, k))) +
      Neck.mulHL _ (Neck.m2 hβ R (2 + 0)) (-Neck.reflH (R + A.s0 (S.πn j)) ϑ (y.2 (S.πn j, k))) = _
    rw [(hS j).2, (hS (S.πn j)).2, neg_zero, add_zero R]
    exact congrArg (fun u => Neck.mulHL _ (Neck.m1 hβ R (2 + 0)) u +
      Neck.mulHL _ (Neck.m2 hβ R (2 + 0)) (-Neck.reflH R ϑ (y.2 (S.πn j, k))))
      (Neck.shH_zero_zero (y.2 (j, k)))
  rw [e]
  filter_upwards [val_add_ae _ _, h1, h2] with x hx h1 h2
  rw [hx, h1, h2, gwIsoCmp_Fp_act, map_neg]
  obtain ⟨hl1, hl2⟩ := g2a_lam_eq ha0 ha
  have hp := g2a_rfT (G := gwIsoCmp_Fp G) (gwIsoCmp_Fp_int G) R ϑ x
  rw [hp]
  have e3 : g2aTr a x = (x.1 - R, x.2 - ϑ) := by rw [g2aTr, hl1, hl2]
  rw [e3]
  simp only [Neck.rfT]
  ring

include hβ ha0 ha in
/-- **The representative of `β_a'(r⁺ - τr⁻)`** for `v` representing the section `η`:
`b' e_k*(F(x) - F(x - λ_a))`, `F` the reading of `η` at the neck `j`. -/
theorem g2a_val_com (hS : gwIso2_IsStd A) (hR : 5 ≤ glLength (gwIsoLen_rho a))
    (k : Fin (Module.finrank ℝ E)) {η : S2 → E}
    (hm : IsMatchingSection sphereNode η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep (X := sphereNode) η v) :
    (H.val (ntComP δ h0 hmono hβ (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j (S.πn j)
      0 k v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => Neck.dβa β (glLength (gwIsoLen_rho a)) x.1 *
        (crd k (gwIsoCmp_Fp (g2aGs (A.node j) η) x) -
          crd k (gwIsoCmp_Fp (g2aGs (A.node j) η) (g2aTr a x))) := by
  set G := g2aGs (A.node j) η with hG
  set R := glLength (gwIsoLen_rho a) with hRdef
  set ϑ := glTwist (gwIsoLen_rho a) with hϑ
  have hc : η (A.node (S.πn j)) = η (A.node j) := by
    have h1 : η (pt 2) = η (-pt 2) := hm _ _ rfl
    rw [S.node_π]
    rcases gwIsoIR_node j with hn | hn <;> rw [hn]
    · rw [gwIso_R_pt2, h1]
    · rw [gwIso_R_neg_pt2, h1]
  have hvj : (H.val (neckWL δ h0 hmono 0 (j, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (crd k (gwIsoCmp_Fp G x) - crd k (η (A.node j))) :=
    (hr.2 j k).2.trans (Eventually.of_forall fun x => g2a_neckRep hS j k η x)
  have hvπ : (H.val (neckWL δ h0 hmono 0 (S.πn j, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st x.1 * (crd k (gwIsoCmp_Fp G (-x)) - crd k (η (A.node j))) :=
    (hr.2 (S.πn j) k).2.trans (Eventually.of_forall fun x => by
      rw [g2a_neckRep hS (S.πn j) k η x, g2aGs_R S j, hc]
      simp only [gwIsoCmp_Fp, gwIsoCmp_R_P, hG])
  have hw : (H.val (Neck.reflH R ϑ (neckWL δ h0 hmono 0 (S.πn j, k) v)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => st (Neck.rfT R ϑ x).1 *
        (crd k (gwIsoCmp_Fp G (-(Neck.rfT R ϑ x))) - crd k (η (A.node j))) :=
    (Neck.val_reflH R ϑ _).trans
      ((Neck.measurePreserving_rfT R ϑ).quasiMeasurePreserving.ae_eq_comp hvπ)
  have h1 := gwIsoCmp_val_mulHL (Neck.mult_dβa (R := R) hβ (2 + 0))
    (u := incl32L δ h0 hmono 0 (neckWL δ h0 hmono 0 (j, k) v)) hvj
  have h2 := gwIsoCmp_val_mulHL (Neck.mult_neg_dβa (R := R) hβ (2 + 0))
    (u := incl32L δ h0 hmono 0 (Neck.reflH R ϑ (neckWL δ h0 hmono 0 (S.πn j, k) v))) hw
  rw [ntSmGlComP_eq]
  filter_upwards [val_add_ae _ _, h1, h2] with x hx h1 h2
  refine hx.trans ?_
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  obtain ⟨hl1, hl2⟩ := g2a_lam_eq ha0 ha
  have hp := g2a_rfT (G := gwIsoCmp_Fp G) (gwIsoCmp_Fp_int G) R ϑ x
  have e3 : g2aTr a x = (x.1 - R, x.2 - ϑ) := by rw [g2aTr, hl1, hl2]
  rw [hp, e3]
  simp only [Neck.rfT]
  linear_combination (crd k (gwIsoCmp_Fp G x) - crd k (η (A.node j))) * g2a_dβ_st hβ hR x.1 -
    (crd k (gwIsoCmp_Fp G (x.1 - R, x.2 - ϑ)) - crd k (η (A.node j))) * g2a_dβ_st' hβ hR x.1

end Block

/-! ## 4. The identity -/

section Identity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))} (S : gwIso_Sym A) (j : Fin A.nn)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) (G : GlueDataN A)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "a1" => gwIsoKP_a1 A hF
local notation "TT" => g2aFam J S j δ h0 hmono hD hS hF hδ0 hδ G

/-- **`T_0 v` represents `∂̄η_v`.** -/
theorem g2a_isFormRep_zero (v : SE 0) :
    IsFormRep (projF (X := sphereNode) (J.J 0) (dForm (X := sphereNode) (gwIsoU_eta hD v)))
      ((TT) 0 0 v).1 := by
  have e : ((TT) 0 0 v).1 = linOpN g1xb_chartsOnto G δ h0 hmono (J.J 0) v.1 := by
    rw [g2aFam_zero]
    exact toBase_linOpNL g1xb_chartsOnto G δ h0 hmono 0 (J.J 0) v.1
  rw [e]
  exact isFormRep_linOpN g1xb_chartsOnto (g1xb_neckSmooth ((g1xbStd_iff A).2 hS)) G
    (gwIsoU_eta_spec hD v).1 (gwIsoU_eta_spec hD v).2.2 (J.J 0)

lemma g2a_continuous_Gn {f : S2 → E} (hf : Continuous (gwIsoCmp_Fp f)) (j : Fin A.nn) :
    Continuous (gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) f)) := by
  rcases gwIsoIR_node j with hn | hn <;> rw [hn]
  · rwa [gwIsoCmp_Gn_pt2]
  · rw [gwIsoCmp_Gn_neg2]
    have : gwIsoCmp_Fp (gwIsoFHG_act f) = fun x => -gwIsoCmp_Fp f (-x) :=
      funext fun x => gwIsoCmp_Fp_act f x
    rw [this]
    exact (hf.comp continuous_neg).neg

lemma g2a_continuous_Gs {f : S2 → E} (hf : Continuous (gwIsoCmp_Fp f)) (j : Fin A.nn) :
    Continuous (gwIsoCmp_Fp (g2aGs (A.node j) f)) := by
  rcases gwIsoIR_node j with hn | hn <;> rw [hn]
  · rwa [g2aGs_pt2]
  · rw [g2aGs_neg2]
    have : gwIsoCmp_Fp (fun z => f (gwIso_R z)) = fun x => gwIsoCmp_Fp f (-x) :=
      funext fun x => by simp only [gwIsoCmp_Fp, gwIsoCmp_R_P]
    rw [this]
    exact hf.comp continuous_neg

/-- The reading is additive. -/
lemma g2a_read_sub (ξ ζ : Form E sphereNode) :
    gwIsoCmp_read (ξ - ζ) = gwIsoCmp_read ξ - gwIsoCmp_read ζ := by
  have h := gwIsoCmp_read_add (ξ - ζ) ζ
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- **The identity in the coordinates of the neck `j`**: for `ξ` representing `T_a v` with
continuous reading, `η = η_v` and `d` the reading of `ξ - ∂̄η`,
`b d(x) + (1 - b) d(x - λ_a) = ½ b' (F(x) - F(x - λ_a))` for `-1 < s < R + 1`. -/
theorem g2a_hat_identity_neck {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < a1) (v : SE 0)
    {ξ : Form E sphereNode} (hξ : Continuous (gwIsoCmp_Fp (gwIsoCmp_read ξ)))
    (hr : IsFormRep ξ ((TT) a 0 v).1) {η d : S2 → E}
    (hηd : η = gwIsoU_eta hD v) (hd : d = gwIsoCmp_read (ξ - projF (X := sphereNode) (J.J 0)
      (dForm (X := sphereNode) (gwIsoU_eta hD v))))
    (x : ℝ × ℝ) (h1 : -1 < x.1) (h2 : x.1 < (gwIsoG_lam a).re + 1) :
    Neck.βa stdCutoff (gwIsoG_lam a).re x.1 • gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) d) x +
        (1 - Neck.βa stdCutoff (gwIsoG_lam a).re x.1) •
          gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) d) (g2aTr a x) =
      ((1 / 2 : ℝ) * Neck.dβa stdCutoff (gwIsoG_lam a).re x.1) •
        (gwIsoCmp_Fp (g2aGs (A.node j) η) x -
          gwIsoCmp_Fp (g2aGs (A.node j) η) (g2aTr a x)) := by
  have hβ := isCutoff_stdCutoff
  have ha : ‖a‖ < 1 / 2 := gwIsoKP_a1_half hF h
  have hη : GwIsoGSec η := hηd ▸ gwIsoG_sec_eta hD hS v
  rw [← hηd] at hd
  obtain ⟨hl1, hl2⟩ := g2a_lam_eq ha0 ha
  set R := (gwIsoG_lam a).re with hRd
  have hR : 6 < R := by
    rw [hRd, gwIsoG_lam_re ha0 ha]
    linarith [Neck.four_lt_glLength ha0 ha]
  set D := gwIsoCmp_Fp (gwIsoCmp_Gn (A.node j) d) with hDd
  set F := gwIsoCmp_Fp (g2aGs (A.node j) η) with hFd
  -- continuity
  have hdc : Continuous (gwIsoCmp_Fp d) := by
    have e : gwIsoCmp_Fp d = fun x => gwIsoCmp_Fp (gwIsoCmp_read ξ) x -
        g2aDb J (gwIsoCmp_Fp η) x := by
      funext x
      rw [← g2a_Fp_read_dbar J hη x, hd, g2a_read_sub]
      rfl
    rw [e]
    exact hξ.sub (g2aDb_continuous J (g2a_Fp_contDiff hη))
  have hDc : Continuous D := g2a_continuous_Gn hdc j
  have hFc : Continuous F := g2a_continuous_Gs (g2a_Fp_contDiff hη).continuous j
  have hTr : Continuous (g2aTr a) :=
    (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
  have hbc : Continuous fun x : ℝ × ℝ => Neck.βa stdCutoff R x.1 :=
    (Neck.contDiff_βa hβ).continuous.comp continuous_fst
  have hb'c : Continuous fun x : ℝ × ℝ => Neck.dβa stdCutoff R x.1 :=
    (Neck.contDiff_dβa hβ).continuous.comp continuous_fst
  have hstc : Continuous fun x : ℝ × ℝ => st x.1 :=
    Real.smoothTransition.continuous.comp continuous_fst
  have hstc' : Continuous fun x : ℝ × ℝ => st (R - x.1) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub continuous_fst)
  have hper : ∀ (f : S2 → E) (s t : ℝ) (n : ℤ),
      gwIsoCmp_Fp f (g2aTr a (s, t + n)) = gwIsoCmp_Fp f (g2aTr a (s, t)) := fun f s t n => by
    simp only [g2aTr]
    rw [show t + n - (gwIsoG_lam a).im = t - (gwIsoG_lam a).im + n by ring, gwIsoCmp_Fp_int]
  -- the identity with the cut-offs of the neck blocks
  have key : ∀ x : ℝ × ℝ, (Neck.βa stdCutoff R x.1 * st x.1) • D x +
      ((1 - Neck.βa stdCutoff R x.1) * st (R - x.1)) • D (g2aTr a x) -
      ((1 / 2 : ℝ) * Neck.dβa stdCutoff R x.1) • (F x - F (g2aTr a x)) = 0 := by
    refine g2a_zero_of_ae ?_ ?_ ?_
    · exact (((hbc.mul hstc).smul hDc).add (((continuous_const.sub hbc).mul hstc').smul
        (hDc.comp hTr))).sub ((continuous_const.mul hb'c).smul (hFc.sub (hFc.comp hTr)))
    · intro s t n
      simp only [hDd, hFd, hper, gwIsoCmp_Fp_int]
    · intro k
      have hsub : IsFormRep (ξ - projF (X := sphereNode) (J.J 0) (dForm (X := sphereNode) η))
          (((TT) a 0 v).1 - ((TT) 0 0 v).1) := by
        rw [hηd]
        exact hr.sub (g2a_isFormRep_zero J S j δ h0 hmono hD hS hF hδ0 hδ G v)
      have hm : IsMatchingSection sphereNode η := hηd ▸ (gwIsoU_eta_spec hD v).2.1
      have hre : IsRep (X := sphereNode) η v.1 := by
        rw [hηd]
        exact (gwIsoU_eta_spec hD v).2.2
      have e1 := g2a_val_hat S j hβ ha0 ha hS k hsub
      have e2 := g2a_val_com S j hβ ha0 ha hS (by rw [← hl1]; linarith) k hm hre
      have e3 : ntHat δ h0 hmono hβ (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j
          (S.πn j) 0 k (((TT) a 0 v).1 - ((TT) 0 0 v).1) =
          (1 / 2 : ℝ) • ntComP δ h0 hmono hβ (glLength (gwIsoLen_rho a))
            (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k v.1 := by
        rw [map_sub, g2aFam_of_ne J S j δ h0 hmono hD hS hF hδ0 hδ G ha0 h, g2aFam_zero]
        exact sub_eq_iff_eq_add'.2 (ntSmFilledOp_glue J δ h0 hmono
          (g2aNode J S j δ h0 hmono hD hS hF hδ0 hδ G) _ _ v k)
      rw [e3] at e1
      filter_upwards [e1, e2, val_smul_ae (1 / 2 : ℝ) (ntComP δ h0 hmono hβ
        (glLength (gwIsoLen_rho a)) (glTwist (gwIsoLen_rho a)) j (S.πn j) 0 k v.1)] with x e1 e2 e4
      rw [e4, e2, ← hl1, ← hd] at e1
      simp only [map_add, map_sub, map_smul, smul_eq_mul, Pi.zero_apply]
      linear_combination -e1
  -- `d = 0` near the circle `s = 0`
  have hz1 : ∀ x : ℝ × ℝ, 0 < x.1 → x.1 < 1 → D x = 0 := by
    intro x hx1 hx2
    have hk := key x
    rw [Neck.βa_one hβ (R := R) (s := x.1) (by linarith),
      g2a_dβ_zero hβ (R := R) (s := x.1) (Or.inl (by linarith))] at hk
    simp only [one_mul, sub_self, zero_mul, zero_smul, add_zero, mul_zero, sub_zero] at hk
    exact (smul_eq_zero.1 hk).resolve_left (Real.smoothTransition.pos_of_pos hx1).ne'
  have hz2 : ∀ x : ℝ × ℝ, -1 < x.1 → x.1 < 0 → D x = 0 := by
    intro x hx1 hx2
    have hk := key (x.1 + R, x.2 + (gwIsoG_lam a).im)
    have e : g2aTr a (x.1 + R, x.2 + (gwIsoG_lam a).im) = x := by
      ext <;> simp [g2aTr, hRd]
    rw [e, Neck.βa_zero hβ (R := R) (s := x.1 + R) (by linarith),
      g2a_dβ_zero hβ (R := R) (s := x.1 + R) (Or.inr (by linarith))] at hk
    simp only [sub_zero, one_mul, zero_mul, zero_smul, zero_add, mul_zero] at hk
    refine (smul_eq_zero.1 hk).resolve_left (Real.smoothTransition.pos_of_pos ?_).ne'
    linarith
  have hz : ∀ x : ℝ × ℝ, -1 < x.1 → x.1 < 1 → D x = 0 := by
    rintro ⟨s, t⟩ hx1 hx2
    rcases lt_trichotomy s 0 with hs | hs | hs
    · exact hz2 _ hx1 hs
    · subst hs
      have hc : Continuous fun s : ℝ => D (s, t) :=
        hDc.comp (continuous_id.prodMk continuous_const)
      have := closure_minimal (s := Ioo (0 : ℝ) 1) (t := {s | D (s, t) = 0})
        (fun s hs => hz1 (s, t) hs.1 hs.2) (isClosed_eq hc continuous_const)
      rw [closure_Ioo zero_ne_one] at this
      exact this ⟨le_rfl, zero_le_one⟩
    · exact hz1 _ hs hx2
  -- the cut-offs of the neck blocks are `1` where they are needed
  have hk := key x
  rw [sub_eq_zero] at hk
  rw [← hk]
  rcases lt_or_ge x.1 1 with hx | hx
  · rw [hz x h1 hx, Neck.βa_one hβ (R := R) (s := x.1) (by linarith)]
    simp
  · rcases le_or_gt x.1 (R - 1) with hx' | hx'
    · rw [Real.smoothTransition.one_of_one_le hx, Real.smoothTransition.one_of_one_le
        (show 1 ≤ R - x.1 by linarith), mul_one, mul_one]
    · have e : D (g2aTr a x) = 0 := hz _ (by simp only [g2aTr]; linarith)
        (by simp only [g2aTr]; linarith)
      rw [e, Neck.βa_zero hβ (R := R) (s := x.1) (by linarith)]
      simp

end Identity

end GWMemoir

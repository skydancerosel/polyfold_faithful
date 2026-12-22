import GWMemoir.P1Ori14
import GWMemoir.P1BunT8
import GWMemoir.P1BunN3Fam

/-!
# The complex structure `ξ ↦ ξ ∘ j` on the forms of every chart, and the hat gluing

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 7: the
`(0,1)`-forms, `J(u) ξ = -ξ j`), §2.4 (the hat gluing `π̂_a`), Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation), for maps to `S²` with its standard structure `J`.

For a map `u : S → S²` from a nodal surface, let `J_F ξ = -J(u) ∘ ξ`.  On the forms which are
anti-linear off the nodes this is `ξ ∘ j` (`p1ohJf_eq_comp_j`), so it does not depend on the
target coordinates.  In the chart of `S²` at any point `J` is a constant matrix, so `J_F` acts on
the blocks of `ξ` in the discs *and in the necks* by constant matrices:

* `p1ohJB A`: the sc-operator on the fibre blocks of any atlas `A`; **`p1ohJB_isFormRep`**: it maps
  the representatives of `ξ` to those of `J_F ξ`;
* `p1ohJB_mem`, `p1ohJB_sq`: it preserves the fibre, and its square there is `-1`;
  `p1ohJB_eq_p1ordJ0`: on a sphere without nodes it is `p1ordJ0` (`GWMemoir.P1Ori14`);
* for a chart `C : NTChart T c` of a tree of spheres: **`p1ohJB_ntQ₂B`**, **`p1ohJB_ntUB`**,
  **`p1ohJB_ntThL`**: `J_F` commutes with `Q₂ⱼ = χ₄ⱼ Γ⁻¹`, `Uⱼ = χ₃ⱼ Γ` and `Θ⁽ʲ⁾_b = 1 - π̂_b`;
* **`p1ohJC C`**: `J_F` on `F_c = ntFib C`, with `p1ohJC_sq` and **`p1ohJC_rho`**: it commutes with
  the projections `ρ_a = 1 - ∑ⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ` onto the fibres over the gluing parameter `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. `J` in the charts of `S²` -/

/-- `J` read in the chart at `q` is the constant matrix `M_q` (`p1ordM q`). -/
theorem p1oh_tcc_J {q y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) q).source) (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) y q y (jStd.J y w) =
      p1ordM q (tangentCoordChange 𝓘(ℝ, E2) y q y w) := by
  rw [← p1ord_qJMat_eq hy]
  simp only [qJMat, ContinuousLinearMap.comp_apply]
  congr 2
  have h := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := q) (y := y) (z := y) (v := w)
    ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩
  exact (h.trans (tangentCoordChange_self (mem_extChartAt_source _))).symm

/-- The converse direction: from the chart at `q` to that at `y`. -/
theorem p1oh_J_tcc {q y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) q).source) (w : E2) :
    jStd.J y (tangentCoordChange 𝓘(ℝ, E2) q y y w) =
      tangentCoordChange 𝓘(ℝ, E2) q y y (p1ordM q w) := by
  rw [← p1ord_qJMat_eq hy]
  simp only [qJMat, ContinuousLinearMap.comp_apply]
  have h := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := y) (x := q) (y := y) (z := y)
    (v := jStd.J y (tangentCoordChange 𝓘(ℝ, E2) q y y w))
    ⟨⟨mem_extChartAt_source _, hy⟩, mem_extChartAt_source _⟩
  exact (h.trans (tangentCoordChange_self (mem_extChartAt_source _))).symm

/-- At `q` itself `M_q = J(q)`. -/
theorem p1ohM_eq (q : S2) (w : E2) : p1ordM q w = jStd.J q w := by
  have h := p1oh_tcc_J (mem_extChartAt_source (I := 𝓘(ℝ, E2)) q) w
  rw [tangentCoordChange_self (mem_extChartAt_source _),
    tangentCoordChange_self (mem_extChartAt_source _)] at h
  exact h.symm

section Comb

variable (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] {I K L : Type} [Fintype I] [Fintype K]
  [Fintype L] (c : I → L → ℝ) (r : I → L → K)

/-- The map `x ↦ (∑_l c_{o,l} x_{r(o,l)})_o` of finite powers. -/
def p1ohCmb : (K → Z) →L[ℝ] (I → Z) :=
  ContinuousLinearMap.pi fun o => ∑ l, c o l •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => Z) (r o l)

theorem p1ohCmb_apply (x : K → Z) (o : I) : p1ohCmb Z c r x o = ∑ l, c o l • x (r o l) := by
  simp [p1ohCmb]

variable {Z} in
theorem p1ohCmb_map {Z' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] (f : Z →L[ℝ] Z')
    (c : I → L → ℝ) (r : I → L → K) (x : K → Z) (o : I) : f (p1ohCmb Z c r x o) = p1ohCmb Z' c r (fun k => f (x k)) o := by
  simp [p1ohCmb_apply]

end Comb

/-! ## 2. `J_F` on the forms and on the blocks -/

section Blocks

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- **`J_F ξ = -J(u) ∘ ξ`.** -/
def p1ohJf (u : X.S → S2) (ξ : Form E2 X) : Form E2 X := fun y => -((jStd.J (u y)).comp (ξ y))

theorem p1ohJf_apply (ξ : Form E2 X) (y : X.S) (w : E2) :
    p1ohJf u ξ y w = -jStd.J (u y) (ξ y w) := rfl

/-- **`J_F ξ = ξ ∘ j`** where `ξ` is anti-linear. -/
theorem p1ohJf_eq_comp_j {ξ : Form E2 X} (h : IsAntiOff jStd X u ξ) {y : X.S}
    (hy : ∀ p ∈ X.nodes, y ∉ p) : p1ohJf u ξ y = (ξ y).comp (X.j.J y) := by
  have h' := (NodalSurface.mem_antiLinearForms _ X).1 (h y hy)
  ext1 w
  rw [p1ohJf_apply]
  exact (congrArg Neg.neg (h' w)).trans (neg_neg _)

theorem p1oh_J_sq (q : S2) (w : E2) : jStd.J q (jStd.J q w) = -w :=
  congrArg (fun L : E2 →L[ℝ] E2 => L w) (jStd.sq q)

theorem p1ohJf_sq (ξ : Form E2 X) : p1ohJf u (p1ohJf u ξ) = (-1 : ℝ) • ξ := by
  funext y
  ext1 w
  change -jStd.J (u y) (-jStd.J (u y) (ξ y w)) = (-1 : ℝ) • ξ y w
  rw [map_neg, neg_neg, p1oh_J_sq, neg_one_smul]

theorem p1ohJf_anti {ξ : Form E2 X} (h : IsAntiOff jStd X u ξ) :
    IsAntiOff jStd X u (p1ohJf u ξ) := by
  intro y hy
  have h' := (NodalSurface.mem_antiLinearForms _ X).1 (h y hy)
  rw [NodalSurface.mem_antiLinearForms]
  intro w
  have h1 : jStd.J (u y) (ξ y w) = -(ξ y (X.j.J y w)) := h' w
  change jStd.J (u y) (-jStd.J (u y) (ξ y w)) = -(-jStd.J (u y) (ξ y (X.j.J y w)))
  rw [h1, neg_neg, neg_neg]

variable (A : SectionAtlas (E := E2) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`J_F` on the fibre blocks**: `(J_F v)_{·,k} = -∑_l e_k*(M_q e_l) v_{·,l}`, `q` the image of
the centre of the disc, respectively of the nodal point of the neck. -/
def p1ohJB : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) where
  lvl n :=
    (p1ohCmb ((Neck.Zs δ h0 hmono 2) n) (fun o : Ix A => p1bt8c (-p1ordM (u (A.center o.1))) o.2.2)
      fun o l => ((o.1, o.2.1, l) : Ix A)).prodMap
    (p1ohCmb ((Neck.Zs δ h0 hmono 2) n)
      (fun jk : Fin A.nn × Fin (Module.finrank ℝ E2) => p1bt8c (-p1ordM (u (A.node jk.1))) jk.2)
      fun jk l => (jk.1, l))
  incl_comm n x := by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · exact p1ohCmb_map ((Neck.Zs δ h0 hmono 2).incl n)
        (fun o : Ix A => p1bt8c (-p1ordM (u (A.center o.1))) o.2.2)
        (fun o l => ((o.1, o.2.1, l) : Ix A)) x.1 o
    · exact p1ohCmb_map ((Neck.Zs δ h0 hmono 2).incl n)
        (fun jk : Fin A.nn × Fin (Module.finrank ℝ E2) => p1bt8c (-p1ordM (u (A.node jk.1))) jk.2)
        (fun jk l => (jk.1, l)) x.2 jk

variable {A δ h0 hmono}

theorem p1ohJB_fst (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) (o : Ix A) :
    (p1ohJB A δ h0 hmono n v).1 o =
      ∑ l, p1bt8c (-p1ordM (u (A.center o.1))) o.2.2 l • v.1 (o.1, o.2.1, l) :=
  p1ohCmb_apply ((Neck.Zs δ h0 hmono 2) n)
      (fun o : Ix A => p1bt8c (-p1ordM (u (A.center o.1))) o.2.2)
        (fun o l => ((o.1, o.2.1, l) : Ix A)) v.1 o

theorem p1ohJB_snd (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    (p1ohJB A δ h0 hmono n v).2 jk =
      ∑ l, p1bt8c (-p1ordM (u (A.node jk.1))) jk.2 l • v.2 (jk.1, l) :=
  p1ohCmb_apply ((Neck.Zs δ h0 hmono 2) n)
      (fun jk : Fin A.nn × Fin (Module.finrank ℝ E2) => p1bt8c (-p1ordM (u (A.node jk.1))) jk.2)
        (fun jk l => (jk.1, l)) v.2 jk

/-- The combination `∑_l c_l w_l` of blocks pointwise. -/
theorem p1oh_val_comb {ι : Type} [Fintype ι] (c : ι → ℝ)
    (w : ι → H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) (f : ι → ℝ × ℝ → ℝ)
    (h : ∀ l, (H.val (w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] f l) :
    (H.val (∑ l, c l • w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ∑ l, c l * f l p := by
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have e : valCLM (2 + 0) hd (∑ l, c l • w l) = ∑ l, c l • valCLM (2 + 0) hd (w l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  change (valCLM (2 + 0) hd (∑ l, c l • w l) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [e]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun l => c l • valCLM (2 + 0) hd (w l)),
    ae_all_iff.2 fun l => Lp.coeFn_smul (c l) (valCLM (2 + 0) hd (w l)),
    ae_all_iff.2 h] with x h1 h2 h3
  have h3' : ∀ l, (valCLM (2 + 0) hd (w l) : ℝ × ℝ → ℝ) x = f l x := h3
  rw [h1, Finset.sum_congr rfl fun l _ => h2 l]
  simp only [Pi.smul_apply, smul_eq_mul, h3']

/-- **`J_F` on the blocks represents `J_F` on the forms**, in the discs and in the necks. -/
theorem p1ohJB_isFormRep {ξ : Form E2 X} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) : IsFormRep (p1ohJf u ξ) (p1ohJB A δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · change (H.val ((p1ohJB A δ h0 hmono 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [p1ohJB_fst]
    refine (p1oh_val_comb (h0 := h0) (hmono := hmono) _ _ _ fun l => hv.1 i d l).trans
      (.of_eq (g := formDiscRep A i d k (p1ohJf u ξ)) (funext fun p => ?_))
    simp only [formDiscRep]
    by_cases hc : discCut p = 0
    · simp [hc]
    have hy := (A.disc_chart i p (discD_of_discCut_ne hc)).2
    have e : formAt u (A.center i) (p1ohJf u ξ) (X.discPt (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1) = (-p1ordM (u (A.center i)))
          (formAt u (A.center i) ξ (X.discPt (A.center i) (A.ε i) p)
            (EuclideanSpace.single d 1)) := by
      simp only [formAt, ContinuousLinearMap.comp_apply, p1ohJf_apply, map_neg, neg_apply]
      rw [p1oh_tcc_J hy]
    rw [e, ← sum_crd_basis (-p1ordM (u (A.center i))) k]
    simp only [Finset.mul_sum, p1bt8c]
    exact Finset.sum_congr rfl fun l _ => by ring
  · change (H.val ((p1ohJB A δ h0 hmono 0 v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [p1ohJB_snd]
    refine (p1oh_val_comb (h0 := h0) (hmono := hmono) _ _ _ fun l => hv.2 j l).trans
      (.of_eq (g := formNeckRep A j k (p1ohJf u ξ)) (funext fun p => ?_))
    simp only [formNeckRep]
    by_cases hc : p.1 ≤ A.s0 j
    · simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hc)]
    have hy := (A.neck_chart j p (not_le.1 hc).le).2
    have e : X.formInPolar u (p1ohJf u ξ) (A.hol j) (A.node j) p =
        (-p1ordM (u (A.node j))) (X.formInPolar u ξ (A.hol j) (A.node j) p) := by
      simp only [NodalSurface.formInPolar, neg_apply]
      rw [← p1oh_tcc_J hy, ← map_neg]
      rfl
    rw [e, ← sum_crd_basis (-p1ordM (u (A.node j))) k]
    simp only [Finset.mul_sum, p1bt8c]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem p1ohJB_mem {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1ohJB A δ h0 hmono 0 v ∈ fibreSpace jStd A δ h0 hmono := by
  rw [fibreSpace_eq_formsSub] at hv ⊢
  obtain ⟨ξ, ha, hr⟩ := hv
  exact ⟨_, p1ohJf_anti ha, p1ohJB_isFormRep hr⟩

/-- **`J_F² = -1` on the fibre.** -/
theorem p1ohJB_sq {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1ohJB A δ h0 hmono 0 (p1ohJB A δ h0 hmono 0 v) = -v := by
  rw [fibreSpace_eq_formsSub] at hv
  obtain ⟨ξ, -, hr⟩ := hv
  have h2 := p1ohJB_isFormRep (p1ohJB_isFormRep hr)
  rw [p1ohJf_sq] at h2
  rw [h2.unique (hr.smul (-1)), neg_one_smul]

end Blocks

/-- **On the smooth chart `J_F` is `p1ordJ0`** (`ξ ↦ ξ ∘ j`, `GWMemoir.P1Ori14`). -/
theorem p1ohJB_eq_p1ordJ0 {A : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1ohJB A δ h0 hmono 0 v = p1ordJ0 δ h0 hmono v := by
  rw [fibreSpace_eq_formsSub] at hv
  obtain ⟨ξ, ha, hr⟩ := hv
  have e : p1ohJf ncMU ξ = fun y => (ξ y).comp (sphere3.j.J y) := funext fun y =>
    p1ohJf_eq_comp_j ha fun p hp => absurd hp (Set.notMem_empty p)
  exact (p1ohJB_isFormRep hr).unique (e ▸ p1ord_isFormRep_j δ h0 hmono hr)

/-! ## 3. On the forms of the chart of a tree of spheres -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`J_F` commutes with `Q₂ⱼ = χ₄ⱼ Γ⁻¹`.** -/
theorem p1ohJB_ntQ₂B (j : Fin T.k) {v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hv : v ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) :
    ntQ₂B C j 0 (p1ohJB C.ntAtlas C.δ C.h0 C.hmono 0 v) =
      p1ohJB C.A C.δ C.h0 C.hmono 0 (ntQ₂B C j 0 v) := by
  rw [fibreSpace_eq_formsSub] at hv
  obtain ⟨ξ, -, hr⟩ := hv
  rw [ntQ₂B, ntDnFB_zero]
  have h1 := ntDownF_isFormRep C (ntNChi4_for C j) (p1ohJB_isFormRep hr)
  have h2 := p1ohJB_isFormRep (ntDownF_isFormRep C (ntNChi4_for C j) hr)
  have e : ntDownF c (ntNChi4 T j) (p1ohJf c.fold ξ) =
      p1ohJf (fun _ => (pt 2 : S2)) (ntDownF c (ntNChi4 T j) ξ) := by
    funext y
    ext1 w
    change ntNChi4 T j y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)
        (-jStd.J (c.fold y) (ξ y w)) = -jStd.J (pt 2 : S2) (ntNChi4 T j y •
          tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y) (ξ y w))
    by_cases hc : ntNChi4 T j y = 0
    · simp [hc]
    have hy := (ntNChi4_for C j).supp y (subset_tsupport _ hc)
    rw [map_neg, p1oh_tcc_J hy, ← p1ohM_eq, map_smul, smul_neg]
  rw [e] at h1
  exact h1.unique h2

/-- **`J_F` commutes with `Uⱼ = χ₃ⱼ Γ`.** -/
theorem p1ohJB_ntUB (j : Fin T.k) {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono) :
    ntUB C j 0 (p1ohJB C.A C.δ C.h0 C.hmono 0 w) =
      p1ohJB C.ntAtlas C.δ C.h0 C.hmono 0 (ntUB C j 0 w) := by
  rw [fibreSpace_eq_formsSub] at hw
  obtain ⟨ξ, -, hr⟩ := hw
  rw [ntUB, ntUpFB_zero]
  have h1 := ntUpF_isFormRep C (ntNChi3_for C j) (p1ohJB_isFormRep hr)
  have h2 := p1ohJB_isFormRep (ntUpF_isFormRep C (ntNChi3_for C j) hr)
  have e : ntUpF c (ntNChi3 T j) (p1ohJf (fun _ => (pt 2 : S2)) ξ) =
      p1ohJf c.fold (ntUpF c (ntNChi3 T j) ξ) := by
    funext y
    ext1 v
    change ntNChi3 T j y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y)
        (-jStd.J (pt 2 : S2) (ξ y v)) = -jStd.J (c.fold y) (ntNChi3 T j y •
          tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y) (ξ y v))
    by_cases hc : ntNChi3 T j y = 0
    · simp [hc]
    have hy := (ntNChi3_for C j).supp y (subset_tsupport _ hc)
    rw [map_smul, p1oh_J_tcc hy, p1ohM_eq, map_neg, smul_neg]
  rw [e] at h1
  exact h1.unique h2

/-- **`J_F` commutes with `1 - π̂_b`** at a pair of necks, along a constant map: the hat gluing
acts on each coordinate `k` of the values in the same way. -/
theorem p1ohJB_ntThL {X : NodalSurface m} {q : S2} {A : SectionAtlas (E := E2) X (fun _ => q)}
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : Neck.IsCutoff β)
    (R ϑ : ℝ) (jx jy : Fin A.nn) (y : (fibreBlocks A δ h0 hmono) 0) :
    ntThL δ h0 hmono hβ R ϑ jx jy 0 (p1ohJB A δ h0 hmono 0 y) =
      p1ohJB A δ h0 hmono 0 (ntThL δ h0 hmono hβ R ϑ jx jy 0 y) := by
  have hP : ∀ k, ntGP δ h0 hmono jx 0 k (p1ohJB A δ h0 hmono 0 y) =
      ∑ l, p1bt8c (-p1ordM q) k l • ntGP δ h0 hmono jx 0 l y := fun k => by
    change shH (-A.s0 jx) 0 ((p1ohJB A δ h0 hmono 0 y).2 (jx, k)) = _
    rw [p1ohJB_snd]
    erw [map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  have hN : ∀ k, ntGN δ h0 hmono R ϑ jy 0 k (p1ohJB A δ h0 hmono 0 y) =
      ∑ l, p1bt8c (-p1ordM q) k l • ntGN δ h0 hmono R ϑ jy 0 l y := fun k => by
    change -(reflH (R + A.s0 jy) ϑ ((p1ohJB A δ h0 hmono 0 y).2 (jy, k))) = _
    rw [p1ohJB_snd]
    erw [map_sum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ =>
      (congrArg Neg.neg (map_smul _ _ _)).trans (smul_neg _ _).symm
  have hB : ∀ jk : Fin A.nn × Fin (Module.finrank ℝ E2),
      ntThBlk δ h0 hmono hβ R ϑ jx jy 0 jk (p1ohJB A δ h0 hmono 0 y) =
        ∑ l, p1bt8c (-p1ordM q) jk.2 l • ntThBlk δ h0 hmono hβ R ϑ jx jy 0 (jk.1, l) y := by
    rintro ⟨j, k⟩
    simp only [ntThBlk]
    split_ifs with h1 h2
    · simp only [ntTP, ContinuousLinearMap.comp_apply, add_apply, hP, hN, map_sum, map_smul,
        map_add, smul_add, Finset.sum_add_distrib]
    · simp only [ntTN, ContinuousLinearMap.comp_apply, add_apply, neg_apply, hP, hN, map_sum,
        map_smul, map_add, smul_add, Finset.sum_add_distrib, smul_neg, Finset.sum_neg_distrib,
        neg_add]
    · simp
  refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
  · rw [p1ohJB_fst]
    change (0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) = _
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    exact smul_zero (A := H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) _
  · rw [p1ohJB_snd]
    exact hB jk

/-- **The complex structure `J_F` on `F_c = ntFib C`**, level `0`. -/
def p1ohJC : (ntFib C) 0 →L[ℝ] (ntFib C) 0 :=
  ((p1ohJB C.ntAtlas C.δ C.h0 C.hmono 0).comp
    ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).levelSub
      (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) 0).subtypeL).codRestrict _
    fun x => p1ohJB_mem x.2

theorem p1ohJC_coe (x : (ntFib C) 0) :
    (p1ohJC C x).1 = p1ohJB C.ntAtlas C.δ C.h0 C.hmono 0 x.1 := rfl

theorem p1ohJC_sq (x : (ntFib C) 0) : p1ohJC C (p1ohJC C x) = -x :=
  Subtype.ext (p1ohJB_sq x.2)

/-- **`J_F` commutes with `τ_a = ∑ⱼ Uⱼ Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ`.** -/
theorem p1ohJC_tau (a : Fin T.k → ℂ) (x : (ntFib C) 0) :
    p1b3Tau C a (p1ohJC C x) = p1ohJC C (p1b3Tau C a x) := by
  rw [p1b3Tau_apply, p1b3Tau_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => Subtype.ext ?_
  rw [p1ohJC_coe, ntFiUp_coe, ntFiUp_coe]
  rw [← p1ohJB_ntUB C j (ntIdxTh C j (a j) (ntRegQ₂ C j 0 x)).2]
  congr 1
  have hQ : (ntRegQ₂ C j 0 (p1ohJC C x)).1 =
      p1ohJB C.A C.δ C.h0 C.hmono 0 (ntRegQ₂ C j 0 x).1 := by
    rw [ntRegQ₂_coe, ntRegQ₂_coe, p1ohJC_coe]
    exact p1ohJB_ntQ₂B C j x.2
  by_cases h : ntSmSmall (T.ntSmNodeAt jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ j) (a j)
  · rw [ntIdxTh_val C j h, ntIdxTh_val C j h, hQ]
    exact p1ohJB_ntThL _ _ _ _ _ _
  · have e : ∀ z, ntIdxTh C j (a j) z = 0 := fun z => by
      unfold ntIdxTh
      rw [dif_neg h]
      rfl
    rw [e, e]
    exact (map_zero (p1ohJB C.A C.δ C.h0 C.hmono 0)).symm

/-- **`J_F` commutes with the projections `ρ_a`** onto the fibres over `a`. -/
theorem p1ohJC_rho (a : Fin T.k → ℂ) (x : (ntFib C) 0) :
    (p1b3Fam C).P a 0 (p1ohJC C x) = p1ohJC C ((p1b3Fam C).P a 0 x) := by
  rw [p1b3Fam_P, p1b3Fam_P, p1ohJC_tau, map_sub]

end Tree

end GWMemoir

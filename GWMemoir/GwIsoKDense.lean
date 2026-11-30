import GWMemoir.GwIsoKDenseRep

/-!
# Density of the smooth sections with a self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the space
`H^{3,δ₀}_c(S, u*TQ)` is an sc-subspace of the block space.  Here for a constant map, an atlas
whose necks satisfy `gwIsoKD_Charts` and whose nodal points lie in one nodal pair.

* **`gwIsoKD_isRep`**: `Φ` (`gwIsoKD_phi`) maps a tuple whose blocks are `f`, `g` almost
  everywhere, `g` periodic, to the representatives of the glued section `gwIsoKD_sec`.
* `gwIsoKD_sec_self`: glued from its own representatives, a section with equal values at the
  nodal points is itself.
* `gwIsoKD_phi_self`: `Φ` is the identity on the representatives of sections;
  `gwIsoKD_phi_test`: `Φ` maps tuples of test functions to them.
* **`gwIsoKD_sectionsDense_of`**: `SectionsDense`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Almost-everywhere arithmetic -/

section AE

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma gwIsoKD_val_sum {ι : Type*} (s : Finset ι) (u : ι → H k hd) (g : ι → ℝ × ℝ → ℝ)
    (h : ∀ i, (H.val (u i) : ℝ × ℝ → ℝ) =ᵐ[cyl] g i) :
    (H.val (∑ i ∈ s, u i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact val_zero_ae
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [val_add_ae (u a) (∑ i ∈ s, u i), h a, ih] with x h1 h2 h3
    rw [h1, h2, h3, Finset.sum_insert ha]

lemma gwIsoKD_val_add {a b : H k hd} {fa fb : ℝ × ℝ → ℝ}
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] fa) (hb : (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] fb) :
    (H.val (a + b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => fa x + fb x := by
  filter_upwards [val_add_ae a b, ha, hb] with x h1 h2 h3
  rw [h1, h2, h3]

lemma gwIsoKD_val_sub {a b : H k hd} {fa fb : ℝ × ℝ → ℝ}
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] fa) (hb : (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] fb) :
    (H.val (a - b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => fa x - fb x := by
  filter_upwards [val_sub_ae a b, ha, hb] with x h1 h2 h3
  rw [h1, h2, h3]

lemma gwIsoKD_val_smul (c : ℝ) {a : H k hd} {fa : ℝ × ℝ → ℝ}
    (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] fa) :
    (H.val (c • a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => c * fa x := by
  filter_upwards [val_smul_ae c a, ha] with x h1 h2
  rw [h1, h2, smul_eq_mul]

end AE

/-! ## 2. The representatives of `Φ v` -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (F : FormGlueN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {v : (blocks A δ h0 hmono) 0} {f : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
  {g : Fin A.nn × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
  (hf : ∀ ik, (H.val (v.1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] f ik)
  (hg : ∀ jk, (H.val (v.2 jk).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] g jk)
  (hgp : ∀ jk, gwIsoKD_IntPer (g jk))

include hf hg hgp

/-- The disc block `(i, k)` of `Φ v` represents the glued section. -/
theorem gwIsoKD_rep_disc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val ((gwIsoKD_phi hC hT F δ h0 hmono 0 v).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      discCut p * gwIsoKD_secK F f g (fun k => gwIsoKD_cbar δ h0 hmono 0 k v) k
        (X.discPt (A.center i) (A.ε i) p) := by
  set hd := Neck.δ_nonneg δ h0 hmono 0
  set cb := fun k => gwIsoKD_cbar δ h0 hmono 0 k v with hcb
  have e : (gwIsoKD_phi hC hT F δ h0 hmono 0 v).1 (i, k) =
      ∑ i', (F.D i i').op (3 + 0) hd (gwIsoKD_cS hT F i i') (gwIsoKD_sS hT F i i') hd
        (v.1 (i', k)) +
      ∑ j, ∑ a, (F.Dn i j a).op (3 + 0) hd (gwIsoKD_cN hC hT i j a) (gwIsoKD_sN hC hT F i j a)
        hd (Neck.shH 0 (thetaN a) (v.2 (j, k)).2) +
      ∑ j, cb k • toHdisc (gwIsoKD_contDiff_cstD hC hT i j) (gwIsoKD_tsupport_cstD i j) (3 + 0)
        hd := by
    rw [gwIsoKD_phi_disc, gwIsoKD_discRow]
    simp only [add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have h1 : ∀ i', (H.val ((F.D i i').op (3 + 0) hd (gwIsoKD_cS hT F i i') (gwIsoKD_sS hT F i i')
      hd (v.1 (i', k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
        coefS (F.ρ i') (A.center i) (A.ε i) (A.center i') (A.ε i') p *
          f (i', k) ((F.D i i').ψ p) := fun i' =>
    (ChartChange.coeFn_op _ _ _ _).trans
      (ChartChange.comp_congr (gwIsoKD_sS hT F i i') (hf (i', k)))
  have h2 : ∀ j a, (H.val ((F.Dn i j a).op (3 + 0) hd (gwIsoKD_cN hC hT i j a)
      (gwIsoKD_sN hC hT F i j a) hd (Neck.shH 0 (thetaN a) (v.2 (j, k)).2)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun p => bNf A i j a p * g (j, k) (Neck.shT 0 (thetaN a) ((F.Dn i j a).ψ p)) :=
    fun j a => (ChartChange.coeFn_op _ _ _ _).trans
      (ChartChange.comp_congr (gwIsoKD_sN hC hT F i j a) ((Neck.val_shH 0 (thetaN a) _).trans
        ((Neck.measurePreserving_shT 0 (thetaN a)).quasiMeasurePreserving.ae_eq_comp
          (hg (j, k)))))
  have h3 : ∀ j, (H.val (cb k • toHdisc (gwIsoKD_contDiff_cstD hC hT i j)
      (gwIsoKD_tsupport_cstD i j) (3 + 0) hd) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun p => cb k * gwIsoKD_cstD A i j p := fun j =>
    gwIsoKD_val_smul _ (val_toHdisc _ _ _ _)
  rw [e]
  refine (gwIsoKD_val_add (gwIsoKD_val_add (gwIsoKD_val_sum _ _ _ h1)
    (gwIsoKD_val_sum _ _ _ fun j => gwIsoKD_val_sum _ _ _ (h2 j)))
      (gwIsoKD_val_sum _ _ _ h3)).trans (ae_of_all _ fun p => ?_)
  simp only
  rw [Finset.sum_congr rfl fun i' _ => term_eq hT (F.hDK i i') (F.hDψ i i') (f (i', k)) p,
    Finset.sum_congr rfl fun j _ => gwIsoKD_disc_pt hC hT F (hgp (j, k)) i j p]
  simp only [gwIsoKD_secK, gwIsoKD_cstD, mul_add, Finset.mul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The neck remainder `(j, k)` of `Φ v` represents the glued section. -/
theorem gwIsoKD_rep_neck (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    (H.val ((gwIsoKD_phi hC hT F δ h0 hmono 0 v).2 (j, k)).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      Real.smoothTransition p.1 *
        (gwIsoKD_secK F f g (fun k => gwIsoKD_cbar δ h0 hmono 0 k v) k
          (X.polar (A.hol j) (p.1 + A.s0 j, p.2)) - gwIsoKD_cbar δ h0 hmono 0 k v) := by
  set hd := Neck.δ_nonneg δ h0 hmono 0
  set cb := fun k => gwIsoKD_cbar δ h0 hmono 0 k v with hcb
  have e : ((gwIsoKD_phi hC hT F δ h0 hmono 0 v).2 (j, k)).2 =
      Neck.shH (-A.s0 j) 0 (∑ i, ∑ a, Neck.shH 0 (thetaN a)
        ((F.Dd j i a).op (3 + 0) hd (gwIsoKD_cD hC hT F j i a) (gwIsoKD_sD hC hT F j i a) hd
          (v.1 (i, k))) +
        Neck.mulHL (chiN (A.s0 j)) (mult_chiN (A.s0 j) (3 + 0))
          (Neck.shH (A.s0 j) 0 (v.2 (j, k)).2)) -
      cb k • toH (3 + 0) hd (gwIsoKD_isTest_cstS (A.s0 j)) := by
    rw [gwIsoKD_phi_neck, gwIsoKD_neckRow]
    simp only [sub_apply, add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hS1 : ∀ i a, (H.val (Neck.shH 0 (thetaN a) ((F.Dd j i a).op (3 + 0) hd
      (gwIsoKD_cD hC hT F j i a) (gwIsoKD_sD hC hT F j i a) hd (v.1 (i, k)))) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => bDf A j i a (F.ρ i) (Neck.shT 0 (thetaN a) x) *
          f (i, k) ((F.Dd j i a).ψ (Neck.shT 0 (thetaN a) x)) := fun i a =>
    (Neck.val_shH 0 (thetaN a) _).trans
      ((Neck.measurePreserving_shT 0 (thetaN a)).quasiMeasurePreserving.ae_eq_comp
        ((ChartChange.coeFn_op (gwIsoKD_cD hC hT F j i a) (gwIsoKD_sD hC hT F j i a) hd
          (v.1 (i, k))).trans (ChartChange.comp_congr (gwIsoKD_sD hC hT F j i a) (hf (i, k)))))
  have hS2 : (H.val (Neck.mulHL (chiN (A.s0 j)) (mult_chiN (A.s0 j) (3 + 0))
      (Neck.shH (A.s0 j) 0 (v.2 (j, k)).2)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => chiN (A.s0 j) x.1 * g (j, k) (x.1 - A.s0 j, x.2) := by
    filter_upwards [Neck.val_mulHL (chiN (A.s0 j)) (mult_chiN (A.s0 j) (3 + 0))
      (Neck.shH (A.s0 j) 0 (v.2 (j, k)).2), coeFn_shH_s _ (hg (j, k)) (A.s0 j)] with x h1 h2
    exact h1.trans (congrArg (fun r => chiN (A.s0 j) x.1 * r) h2)
  have hW := coeFn_shH_s _ (gwIsoKD_val_add (gwIsoKD_val_sum Finset.univ _ _ fun i =>
    gwIsoKD_val_sum Finset.univ _ _ (hS1 i)) hS2) (-A.s0 j)
  have hc : (H.val (cb k • toH (3 + 0) hd (gwIsoKD_isTest_cstS (A.s0 j))) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun p => cb k * gwIsoKD_cstS (A.s0 j) p :=
    gwIsoKD_val_smul _ (val_toH _)
  rw [e]
  refine (gwIsoKD_val_sub hW hc).trans (ae_of_all _ fun p => ?_)
  simp only [hcb, sub_neg_eq_add, add_sub_cancel_right]
  rw [Finset.sum_congr rfl fun i _ => gwIsoKD_neck_pt hC hT F j i (f (i, k)) _]
  simp only [add_sub_cancel_right, gwIsoKD_cstS]
  set c0 := gwIsoKD_cbar δ h0 hmono 0 k v
  rw [← Finset.mul_sum]
  rcases lt_or_ge p.1 0 with hp | hp
  · rw [Real.smoothTransition.zero_of_nonpos hp.le, chiN_zero (by linarith)]
    ring
  simp only [gwIsoKD_secK]
  rw [Finset.sum_congr rfl fun j' _ => gwIsoKD_chi_nk_polar hC (hgp (j', k)) j j'
    (show A.s0 j ≤ (p.1 + A.s0 j, p.2).1 by simp [hp]) c0]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, add_sub_cancel_right]
  by_cases hχ : chiN (A.s0 j) (p.1 + A.s0 j) = 0
  · rw [hχ]; ring
  · have hp' : 1 / 2 < p.1 := by
      by_contra h
      exact hχ (chiN_zero (by linarith [not_lt.1 h]))
    have hβ := (Real.smoothTransition.pos_of_pos (by linarith : 0 < p.1)).ne'
    field_simp
    ring

/-- **`Φ` reads the glued section**: for a tuple whose blocks are `f`, `g` almost everywhere,
`g` periodic, `Φ v` is the tuple of representatives of the glued section. -/
theorem gwIsoKD_isRep :
    IsRep (gwIsoKD_sec F f g (fun k => gwIsoKD_cbar δ h0 hmono 0 k v))
      (gwIsoKD_phi hC hT F δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · refine (gwIsoKD_rep_disc hC hT F δ h0 hmono hf hg hgp i k).trans (ae_of_all _ fun p => ?_)
    rw [discRep_const (fun _ => rfl), gwIsoKD_crd_sec]
  · change gwIsoKD_cbar δ h0 hmono 0 k v = _
    rw [neckConst, gwIsoKD_crd_sec, gwIsoKD_secK_node hC]
  · refine (gwIsoKD_rep_neck hC hT F δ h0 hmono hf hg hgp j k).trans (ae_of_all _ fun p => ?_)
    simp only [neckRep, tcc_const, neckConst, gwIsoKD_crd_sec, gwIsoKD_secK_node hC]

end Rep

/-! ## 3. Sections glued from their own representatives -/

section Self

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (F : FormGlueN A) (η : Section E X)

lemma gwIsoKD_secTerm_rep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (y : X.S) :
    secTerm (F.ρ i) (A.center i) (A.ε i) (discRep A i k η) y = F.ρ i y * crd k (η y) := by
  by_cases hy : F.ρ i y = 0
  · simp [secTerm, hy]
  have hd := F.hρ i (subset_tsupport _ hy)
  have hpos : 0 < discCut (stripPt (A.center i) (A.ε i) y) := discCut_pos hd.2
  have hpt : X.discPt (A.center i) (A.ε i) (stripPt (A.center i) (A.ε i) y) = y :=
    discPt_placeInv (A.ε_pos i).ne' hd.1
  rw [secTerm, discRep_const (fun _ => rfl), hpt]
  change F.ρ i y / discCut (stripPt (A.center i) (A.ε i) y) *
    (discCut (stripPt (A.center i) (A.ε i) y) * _) = _
  have hne : discCut (stripPt (A.center i) (A.ε i) y) ≠ 0 := hpos.ne'
  field_simp

include hC

lemma gwIsoKD_chi_nk_rep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (y : X.S) :
    chiSN (A.hol j) (A.s0 j) y * gwIsoKD_nk A j (neckRep A j k η) y =
      chiSN (A.hol j) (A.s0 j) y * (crd k (η y) - crd k (η (A.node j))) := by
  by_cases hχ : chiSN (A.hol j) (A.s0 j) y = 0
  · rw [hχ, zero_mul, zero_mul]
  have hz := mem_zSet_of_chiSN_ne hχ
  have hys := zSet_sub (hC.target j) hz
  by_cases h0 : A.hol j y = 0
  · have hy : y = A.node j := (A.hol j).injOn hys (A.isHol j).1 (h0.trans (A.isHol j).2.1.symm)
    subst hy
    rw [gwIsoKD_nk_node, sub_self]
  set L := logE (A.hol j y) with hLdef
  have hyL : X.polar (A.hol j) L = y := by
    rw [NodalSurface.polar_eq, hLdef, expPolar_logE h0, (A.hol j).left_inv hys]
  have hL : 1 / 2 ≤ L.1 - A.s0 j := by
    have := lamN_ge_half h0 (norm_le_of_mem_zSet (hC.target j) hz)
    rwa [gwIsoKD_lamN_eq] at this
  have hβ := (Real.smoothTransition.pos_of_pos (by linarith : 0 < L.1 - A.s0 j)).ne'
  rw [gwIsoKD_nk, if_pos ⟨hys, h0⟩, ← hLdef]
  simp only [neckRep, tcc_const, neckConst, sub_add_cancel]
  rw [show ((L.1, L.2) : ℝ × ℝ) = L from rfl, hyL]
  field_simp

/-- **Glued from its own representatives, a section is itself**, when the constants `c` are its
values at the nodal points. -/
theorem gwIsoKD_sec_self (c : Fin (Module.finrank ℝ E) → ℝ)
    (hc : ∀ j k, c k = crd k (η (A.node j))) :
    gwIsoKD_sec F (fun ik => discRep A ik.1 ik.2 η) (fun jk => neckRep A jk.1 jk.2 η) c = η := by
  funext y
  refine (Module.finBasis ℝ E).ext_elem fun k => ?_
  change crd k _ = crd k _
  rw [gwIsoKD_crd_sec, gwIsoKD_secK]
  simp only [gwIsoKD_secTerm_rep F η, mul_add, gwIsoKD_chi_nk_rep hC η]
  have e : ∀ j, chiSN (A.hol j) (A.s0 j) y * c k +
      chiSN (A.hol j) (A.s0 j) y * (crd k (η y) - crd k (η (A.node j))) =
      chiSN (A.hol j) (A.s0 j) y * crd k (η y) := fun j => by rw [hc j k]; ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
    F.hsum y, one_mul]

end Self

/-! ## 4. Density -/

section Dense

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (hC : gwIsoKD_Charts A) (hT : ChartsOnto X) (F : FormGlueN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hC

/-- **`Φ` is the identity on the representatives of sections**, when the nodal points lie in
one nodal pair. -/
theorem gwIsoKD_phi_self
    (hN : ∀ j j', A.node j = A.node j' ∨ s(A.node j, A.node j') ∈ X.nodes)
    {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionsSub A δ h0 hmono) :
    gwIsoKD_phi hC hT F δ h0 hmono 0 v = v := by
  obtain ⟨η, -, hm, hr⟩ := hv
  have hgp : ∀ jk : Fin A.nn × Fin (Module.finrank ℝ E),
      gwIsoKD_IntPer (neckRep A jk.1 jk.2 η) := fun jk s t n => neckRep_add_int jk.1 jk.2 η s t n
  have h1 := gwIsoKD_isRep hC hT F δ h0 hmono (f := fun ik => discRep A ik.1 ik.2 η)
    (g := fun jk => neckRep A jk.1 jk.2 η) (fun ik => hr.1 ik.1 ik.2)
    (fun jk => (hr.2 jk.1 jk.2).2) hgp
  have hc : ∀ j k, gwIsoKD_cbar δ h0 hmono 0 k v = crd k (η (A.node j)) := by
    intro j k
    have e : ∀ j', neckCL δ h0 hmono 0 (j', k) v = crd k (η (A.node j)) := fun j' => by
      rw [show neckCL δ h0 hmono 0 (j', k) v = (neckBlock v j' k).1 from rfl, (hr.2 j' k).1,
        neckConst]
      rcases hN j' j with h | h
      · rw [h]
      · rw [hm _ _ h]
    simp only [gwIsoKD_cbar, smul_apply, _root_.sum_apply, e, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    have : (A.nn : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
    field_simp
  rw [gwIsoKD_sec_self hC F η _ hc] at h1
  exact IsRep.unique' h1 hr

/-- **`Φ` maps a tuple of test functions to the representatives of a continuous, matching
section.** -/
theorem gwIsoKD_phi_test {w : (blocks A δ h0 hmono) 0}
    (hw1 : ∀ ik, ∃ φ, ∃ hφ : IsTest φ, w.1 ik = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ)
    (hw2 : ∀ jk, ∃ φ, ∃ hφ : IsTest φ,
      (w.2 jk).2 = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ) :
    gwIsoKD_phi hC hT F δ h0 hmono 0 w ∈ sectionsSub A δ h0 hmono := by
  choose φ hφ hwφ using hw1
  choose ψ hψ hwψ using hw2
  refine ⟨gwIsoKD_sec F φ ψ (fun k => gwIsoKD_cbar δ h0 hmono 0 k w),
    isContSection_of_const (fun _ => rfl) (gwIsoKD_continuous_sec hC hT F _
      (fun ik => (hφ ik).smooth.continuous) (fun jk => (hψ jk).smooth.continuous)
      (fun jk => gwIsoKD_intPer_of_isTest (hψ jk)) (fun jk => (hψ jk).bddSupp)),
    gwIsoKD_isMatching_sec hC F _ _ _, gwIsoKD_isRep hC hT F δ h0 hmono
      (fun ik => by rw [hwφ ik]; exact val_toH (hφ ik))
      (fun jk => by rw [hwψ jk]; exact val_toH (hψ jk))
      (fun jk => gwIsoKD_intPer_of_isTest (hψ jk))⟩

omit hC in
/-- **The smooth sections are dense** (Memoir p. 66, `H^{3,δ₀}_c(S, u*TQ)` is an sc-subspace of
the block space): for a constant map and an atlas whose necks satisfy `gwIsoKD_Charts` and whose
nodal points lie in one nodal pair, `SectionsDense`. -/
theorem gwIsoKD_sectionsDense_of (hC : gwIsoKD_Charts A) (hT : ChartsOnto X)
    (hN : ∀ j j', A.node j = A.node j' ∨ s(A.node j, A.node j') ∈ X.nodes)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : SectionsDense A δ h0 hmono := by
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue hC hT
  have huc : Continuous (fun _ : X.S => q) := continuous_const
  have hS := sectionSpace_eq A δ h0 hmono (sectionsClosed huc A δ h0 hmono)
  set Φ := gwIsoKD_phi hC hT F δ h0 hmono with hΦ
  let T : Set ((blocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) |
        ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ
      (univ.pi fun _ => (univ : Set ℝ) ×ˢ {g : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) |
        ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ})
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod
      (dense_pi univ fun _ _ => dense_univ.prod (dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)))
  have hmem : ∀ w, Φ 0 w ∈ sectionSpace A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    rw [hS]
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (sectionsClosed huc A δ h0 hmono) h1
    exact gwIsoKD_phi_test hC hT F δ h0 hmono (fun ik => hw.1 ik (mem_univ _))
      (fun jk => (hw.2 jk (mem_univ _)).2)
  refine (sectionsDense_iff A δ h0 hmono).2 fun k x hx => ?_
  have hx' : (blocks A δ h0 hmono).toBase k x ∈ sectionsSub A δ h0 hmono := by
    rw [← hS]; exact hx
  have hid : Φ k x = x := (blocks A δ h0 hmono).toBase_injective k (by
    rw [hΦ, gwIsoKD_toBase_phi, gwIsoKD_phi_self hC hT F δ h0 hmono hN hx'])
  have hsm : (blocks A δ h0 hmono).smoothLvl k ⊆ Φ k ⁻¹'
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) k ∩
        (blocks A δ h0 hmono).smoothLvl k) := fun y hy => by
    refine ⟨?_, (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
    · change (blocks A δ h0 hmono).toBase k (Φ k y) ∈ sectionSpace A δ h0 hmono
      rw [hΦ, gwIsoKD_toBase_phi]; exact hmem _
    · obtain ⟨y', hy'⟩ := (blocks A δ h0 hmono).mem_smoothLvl_iff.1 hy j
      exact ⟨Φ j y', by rw [hΦ, gwIsoKD_toBase_phi, gwIsoKD_toBase_phi, hy']⟩
  rw [← hid]
  exact closure_mono (image_subset_iff.2 hsm) (image_closure_subset_closure_image
    (Φ k).continuous ⟨x, (blocks A δ h0 hmono).dense_smooth k x, rfl⟩)

end Dense

end GWMemoir

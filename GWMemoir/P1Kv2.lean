import GWMemoir.P1Kv1
import GWMemoir.P1He1
import GWMemoir.P1CCa11

/-!
# Superposition with two sections on the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.7 (composition with
smooth fibre maps on `H^{3+m,δ_m}`).

* **`p1kv_exists_mat`**: the multiplication of a section of a trivial bundle over `S²` by a smooth
  matrix, as an sc-operator;
* `p1kvCoef`, **`p1kv_exists_sup`**: for a smooth `n : S² × ℝ³ × ℝ³ → ℝ³`, the maps
  `(p, v) ↦ n(z, p(z), v(z))` on blocks, jointly sc-smooth in both sections, with values read in
  `TS²` along the identity and in the trivial bundle.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

lemma p1kv_chi_one {p : ℝ × ℝ} (h : discCut p ≠ 0) : chiP p = 1 := by
  have e := discCut_mul_chiP p
  have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h)

/-! ## 1. Multiplication by a smooth matrix -/

section Mat

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coefficients of the multiplication by `M`. -/
def p1kvMc (M : S2 → E' →L[ℝ] E'') (o : SIx (p1nsCst E'' As)) (t : SIx (p1nsCst E' As))
    (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then
    chiP p * crd o.2 (M (p1nsDp (As.center o.1) (As.ε o.1) p) (Module.finBasis ℝ E' t.2)) else 0

lemma p1kvMc_supp (M : S2 → E' →L[ℝ] E'') (o : SIx (p1nsCst E'' As)) (t : SIx (p1nsCst E' As)) :
    tsupport (p1kvMc As M o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1kvMc
  split_ifs <;> simp [h0]

lemma p1kvMc_smooth {M : S2 → E' →L[ℝ] E''} (hM : ContMDiff 𝐈 𝓘(ℝ, E' →L[ℝ] E'') ∞ M)
    (o : SIx (p1nsCst E'' As)) (t : SIx (p1nsCst E' As)) : ContDiff ℝ ∞ (p1kvMc As M o t) := by
  unfold p1kvMc
  split_ifs
  · have h1 : ContDiff ℝ ∞ fun p => M (p1nsDp (As.center o.1) (As.ε o.1) p) :=
      contMDiff_iff_contDiff.1 (hM.comp (contMDiff_p1nsDp _ _))
    exact contDiff_chiP.mul ((contDiff_crd _).comp (h1.clm_apply contDiff_const))
  · exact contDiff_const

/-- **The multiplication by a smooth matrix is an sc-operator.** -/
theorem p1kv_exists_mat {M : S2 → E' →L[ℝ] E''} (hM : ContMDiff 𝐈 𝓘(ℝ, E' →L[ℝ] E'') ∞ M) :
    ∃ F : ScOperator (blocks (p1nsCst E' As) δ h0 hmono) (blocks (p1nsCst E'' As) δ h0 hmono),
      ∀ (ξ : S2 → E') (v : (blocks (p1nsCst E' As) δ h0 hmono) 0),
        IsRep (A := p1nsCst E' As) ξ v →
        IsRep (A := p1nsCst E'' As) (fun y => M y (ξ y)) (F 0 v) := by
  refine ⟨p1nsMul δ h0 hmono (p1kvMc As M) (p1kvMc_smooth As hM) (p1kvMc_supp As M),
    fun ξ v hv => ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl
      (p1nsCst E'' As)).elim j⟩⟩
  filter_upwards [coeFn_p1nsMul (A := p1nsCst E' As) (A' := p1nsCst E'' As) (p1kvMc As M)
      (p1kvMc_smooth As hM) (p1kvMc_supp As M) v (i, k),
    ae_all_iff.2 fun t : SIx (p1nsCst E' As) => hv.1 t.1 t.2] with p h1 h2
  change (H.val ((p1nsMul δ h0 hmono (p1kvMc As M) (p1kvMc_smooth As hM) (p1kvMc_supp As M) 0 v).1
    (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [h1]
  simp only [discBlock] at h2
  simp only [h2, p1ns_discRep_cst3]
  set y := sphere3.discPt (As.center i) (As.ε i) p with hy
  have e : crd k (M y (ξ y)) = ∑ l, crd k (M y (Module.finBasis ℝ E' l)) * crd l (ξ y) := by
    conv_lhs => rw [← (Module.finBasis ℝ E').sum_repr (ξ y)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [e, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : p1kvMc As M (i, k) (i, l) p = chiP p * crd k (M y (Module.finBasis ℝ E' l)) :=
      if_pos rfl
    have h4 : discRep (p1nsCst E' As) i l ξ p = discCut p * crd l (ξ y) :=
      p1ns_discRep_cst3 i l ξ p
    rw [h3]
    refine (congrArg (fun r => chiP p * crd k (M y (Module.finBasis ℝ E' l)) * r) h4).trans ?_
    by_cases hc : discCut p = 0
    · rw [hc]; ring
    · rw [p1kv_chi_one hc]; ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ => ?_
    have h3 : p1kvMc As M (i, k) (b, l) p = 0 := if_neg fun h => hb (Fin.ext h.symm)
    rw [h3, zero_mul]
  · simp

end Mat

/-! ## 2. The composition with a smooth fibre map -/

section Sup

/-- The second section, read in `ℝ³`. -/
def p1kvBOf : P1nf4PS ℝ →L[ℝ] E3 :=
  ∑ l : Fin (Module.finrank ℝ E3),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ P1nsIx (Module.finrank ℝ ℝ) => ℝ)
      (Sum.inr (Sum.inr (1, l)))).smulRight (Module.finBasis ℝ E3 l)

lemma p1kvBOf_eq (P : P1nf4PS ℝ) {A : E3}
    (h : ∀ l, P (Sum.inr (Sum.inr (1, l))) = crd l A) : p1kvBOf P = A := by
  simp only [p1kvBOf, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, h]
  exact (Module.finBasis ℝ E3).sum_repr A

variable (R : S2 → E2 → E3 →L[ℝ] E2) (n : S2 × (E3 × E3) → E3)

/-- The value of the coefficient: `n` at the point, read by `R`. -/
def p1kvSg (z : S2) (ε : ℝ) (P : P1nf4PS ℝ) : E2 :=
  R z (p1nsPl z ε (p1nf4PtOf P)) (n (p1nsDp z ε (p1nf4PtOf P), (p1nf4AOf P, p1kvBOf P)))

lemma p1kvSg_smooth {R : S2 → E2 → E3 →L[ℝ] E2} (hR : ∀ z, ContDiff ℝ ∞ (R z))
    {n : S2 × (E3 × E3) → E3} (hn : ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞ n) (z : S2)
    (ε : ℝ) : ContDiff ℝ ∞ (p1kvSg R n z ε) := by
  have h1 : ContMDiff 𝓘(ℝ, P1nf4PS ℝ) (𝐈.prod 𝓘(ℝ, E3 × E3)) ∞ fun P : P1nf4PS ℝ =>
      (p1nsDp z ε (p1nf4PtOf P), (p1nf4AOf P, p1kvBOf P)) :=
    ((contMDiff_p1nsDp z ε).comp p1nf4PtOf.contDiff.contMDiff).prodMk
      (p1nf4AOf.contDiff.prodMk p1kvBOf.contDiff).contMDiff
  have h2 : ContDiff ℝ ∞ fun P : P1nf4PS ℝ =>
      n (p1nsDp z ε (p1nf4PtOf P), (p1nf4AOf P, p1kvBOf P)) :=
    contMDiff_iff_contDiff.1 (hn.comp h1)
  exact ((hR z).comp ((contDiff_p1nsPl z ε).comp p1nf4PtOf.contDiff)).clm_apply h2

/-- **The coefficients of the composition.** -/
def p1kvCoef (As : SectionAtlas (E := E2) sphere3 ncMU) {R : S2 → E2 → E3 →L[ℝ] E2}
    (hR : ∀ z, ContDiff ℝ ∞ (R z)) {n : S2 × (E3 × E3) → E3}
    (hn : ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞ n) :
    P1nsCoef As (Module.finrank ℝ ℝ) where
  g i k P := chiP (p1nf4PtOf P) * crd k (p1kvSg R n (As.center i) (As.ε i) P)
  cd i k := (contDiff_chiP.comp p1nf4PtOf.contDiff).mul
    ((contDiff_crd k).comp (p1kvSg_smooth hR hn _ _))
  g0 i k := by rw [map_zero, chiP_zero, zero_mul]

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

local notation "B3" => blocks (p1nsCst E3 As) δ h0 hmono

/-- The inputs of the composition: two sections. -/
def p1kvSx : ((B3).prod B3) 0 → (p1nsX (Module.finrank ℝ ℝ) As δ h0 hmono) 0 :=
  scPair (ScOperator.zeroOp ((B3).prod B3) (ScBanach.const (Fin (Module.finrank ℝ ℝ) → ℝ)) 0)
    (scPair (fun q => q.1) (scPair (fun q => q.2) (ScOperator.zeroOp ((B3).prod B3) B3 0)))

lemma p1kvSx_smooth : IsScSmooth univ (p1kvSx As δ h0 hmono) := by
  have hd : IsScDomain ((B3).prod B3) univ := isScDomain_univ _
  exact ((ScOperator.zeroOp _ _).isScSmooth hd).scPair hd
    (((ScBanach.prodFstOp B3 B3).isScSmooth hd).scPair hd
      (((ScBanach.prodSndOp B3 B3).isScSmooth hd).scPair hd
        ((ScOperator.zeroOp _ _).isScSmooth hd)))

/-- The pointwise value of the output blocks. -/
lemma p1kv_sup_ae (GB : GlueData (p1nsCst E3 As)) {R : S2 → E2 → E3 →L[ℝ] E2}
    (hR : ∀ z, ContDiff ℝ ∞ (R z)) {n : S2 × (E3 × E3) → E3}
    (hn : ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞ n) {ξ ζ : S2 → E3}
    {q : ((B3).prod B3) 0} (h1 : IsRep (A := p1nsCst E3 As) ξ q.1)
    (h2 : IsRep (A := p1nsCst E3 As) ζ q.2) (i : Fin As.nd) (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((p1nsSB GB δ h0 hmono (p1kvCoef As hR hn) 0 (p1kvSx As δ h0 hmono q)).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * crd k (R (As.center i) (p1nsPl (As.center i)
        (As.ε i) p) (n (p1nsDp (As.center i) (As.ε i) p,
          (ξ (p1nsDp (As.center i) (As.ε i) p), ζ (p1nsDp (As.center i) (As.ε i) p))))) := by
  filter_upwards [coeFn_p1nsSB GB δ h0 hmono (p1kvCoef As hR hn) 0 (p1kvSx As δ h0 hmono q) (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB h1 i l, ae_all_iff.2 fun l => p1ns_rec_rep GB h2 i l]
    with p hp k1 k2
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  change discCut p * (chiP (p1nf4PtOf _) * crd k (p1kvSg R n z ε _)) = _
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi := p1kv_chi_one hdc
  set P := p1nsPt GB δ h0 hmono 0 ((p1kvSx As δ h0 hmono q).1 : Fin (Module.finrank ℝ ℝ) → ℝ)
    (p1nsV (p1kvSx As δ h0 hmono q)) i p with hP
  have hpt : p1nf4PtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hA : p1nf4AOf P = ξ (p1nsDp z ε p) := by
    refine p1nf4AOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δ h0 hmono 0 q.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [k1 l, hchi, one_mul]; rfl
  have hB : p1kvBOf P = ζ (p1nsDp z ε p) := by
    refine p1kvBOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δ h0 hmono 0 q.2).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [k2 l, hchi, one_mul]; rfl
  change discCut p * (chiP (p1nf4PtOf P) * crd k (R z (p1nsPl z ε (p1nf4PtOf P))
    (n (p1nsDp z ε (p1nf4PtOf P), (p1nf4AOf P, p1kvBOf P))))) = _
  rw [hpt, hA, hB, hchi, one_mul]

/-- **The composition `(ξ, ζ) ↦ n(y, ξ(y), ζ(y))`**, jointly sc-smooth in both sections, read in
`TS²` along the identity and in the trivial bundle with fibre `T_{e₂}S²`. -/
theorem p1kv_exists_sup {n : S2 × (E3 × E3) → E3}
    (hn : ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞ n) :
    (∃ N : ((B3).prod B3) 0 → (blocks As δ h0 hmono) 0, IsScSmooth univ N ∧
      ∀ (ξ ζ : S2 → E3) (q : ((B3).prod B3) 0), IsRep (A := p1nsCst E3 As) ξ q.1 →
        IsRep (A := p1nsCst E3 As) ζ q.2 →
        IsRep (A := As) (fun y => (retrD y (n (y, (ξ y, ζ y))) : E2)) (N q)) ∧
    ∃ N : ((B3).prod B3) 0 → (blocks (p1nsCst E2 As) δ h0 hmono) 0, IsScSmooth univ N ∧
      ∀ (ξ ζ : S2 → E3) (q : ((B3).prod B3) 0), IsRep (A := p1nsCst E3 As) ξ q.1 →
        IsRep (A := p1nsCst E3 As) ζ q.2 →
        IsRep (A := p1nsCst E2 As) (fun y => (retrD (pt 2) (n (y, (ξ y, ζ y))) : E2)) (N q) := by
  obtain ⟨GB⟩ := exists_glueData (E := E3) (u := fun _ : sphere3.S => (0 : E3)) sphere3_chartsOnto
    (p1nsCst E3 As) rfl
  have hR1 : ∀ z, ContDiff ℝ ∞ (fun x : E2 => lbM z x) := fun z => contDiff_lbM z
  have hR2 : ∀ z : S2, ContDiff ℝ ∞ (fun _ : E2 => (retrD (pt 2) : E3 →L[ℝ] E2)) :=
    fun z => contDiff_const
  have hs : ∀ {R : S2 → E2 → E3 →L[ℝ] E2} (hR : ∀ z, ContDiff ℝ ∞ (R z)),
      IsScSmooth univ fun q => p1nsSB GB δ h0 hmono (p1kvCoef As hR hn) 0
        (p1kvSx As δ h0 hmono q) := fun hR =>
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _)
      (isScSmooth_p1nsSB GB δ h0 hmono _ isOpen_univ) (p1kvSx_smooth As δ h0 hmono)
      (mapsTo_univ _ _)
  refine ⟨⟨_, hs hR1, fun ξ ζ q h1 h2 => ⟨fun i k => ?_, fun j =>
    (isEmpty_neck_of_nodes_empty rfl As).elim j⟩⟩, _, hs hR2, fun ξ ζ q h1 h2 => ⟨fun i k => ?_,
      fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩⟩
  · filter_upwards [p1kv_sup_ae As δ h0 hmono GB hR1 hn h1 h2 i k] with p hp
    exact hp.trans (congrArg (fun w : E2 => discCut p * crd k w) (lbM_eq_tcc _ _ _))
  · filter_upwards [p1kv_sup_ae As δ h0 hmono GB hR2 hn h1 h2 i k] with p hp
    exact hp.trans (p1ns_discRep_cst3 (As := As) i k
      (fun y => (retrD (pt 2) (n (y, (ξ y, ζ y))) : E2)) p).symm

end Sup

end GWMemoir

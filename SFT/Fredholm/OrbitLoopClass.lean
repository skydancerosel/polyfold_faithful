import SFT.Fredholm.LoopSolutions
import SFT.Fredholm.FrozenOperator

/-!
# The class of the rotations of an asymptotic operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; *Polyfold and SFT Notes II*, Theorem G.4.

`A = -J ∂_t - S₀(t)` with symmetric `S₀`; the kernel of `A` consists of constant loops, and `|μ| ≥ ρ` for the other points `μ` of the spectrum.

* `loopRot S₀`: the loops `t ↦ S₀(t + r)`, `r ∈ ℝ`.
* **`loopClass_of_symm`**: they form a class in the sense of `SFT.Fredholm.LoopClass`, with a projection onto the constants in the kernel.  The bounds do
  not depend on `r`.
* **`LoopClass.reflect`**, **`LoopClass.union`**: the loops `-S(-t)`, which occur at the other end of a neck, and unions of two classes.
* **`loopClass_orbit`**: the operator over a non-degenerate periodic orbit, in the frame `ℂ ⊕ F` of the special coordinates, with the loops at both ends;
  the kernel is `ℂ ⊕ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real RealInnerProductSpace
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.NeckNeg
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ## 1. Coordinates in an orthonormal basis -/

section Coord

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (b : OrthonormalBasis (Fin n) ℝ V) {ι : Type*} {k : ℕ} {δ : ℝ}

theorem uniCyl_of_inner {F : ι → ℝ × ℝ → V} (hc : ∀ i, Continuous (F i)) (hp : ∀ i s t, F i (s, t + 1) = F i (s, t)) (hδ : 0 ≤ δ)
    (h : ∀ j, UniH k δ fun i p => ⟪b j, F i p⟫) : UniCyl k δ F := by
  refine ⟨hc, hp, fun ℓ => ?_⟩
  refine (UniH.sum Finset.univ hδ fun j _ => (h j).const_mul (c := fun _ => ℓ (b j)) (B := |ℓ (b j)|) fun _ => le_rfl).congr' fun i p => ?_
  conv_rhs => rw [← b.sum_repr (F i p)]
  simp only [map_sum, map_smul, smul_eq_mul, b.repr_apply_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem ext_coord {v w : V} (h : ∀ j, ⟪b j, v⟫ = ⟪b j, w⟫) : v = w := by
  rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [b.repr_apply_apply, h]

theorem inner_clm (A : V →L[ℝ] V) (j : Fin n) (w : V) : ∑ l, ⟪b j, A (b l)⟫ * ⟪b l, w⟫ = ⟪b j, A w⟫ := by
  conv_rhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, b.repr_apply_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

variable {b} {J : ComplexStr V} {S₀ : C(S¹, V →L[ℝ] V)}

/-- The operator `dOpC` in coordinates. -/
theorem dOpC_ae (hk : 2 ≤ k) {hδ : 0 ≤ δ} (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) {c : V} {h : ℝ × ℝ → V} (hh : AsymClass (k + 1) δ c h)
    (hc : ∀ x, S₀ x c = 0) (p : (Fin n → H (k + 1) hδ) × kerLoops J S₀)
    (h1 : ∀ j, (valCLM (k + 1) hδ (p.1 j) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ⟪b j, h x + (2 * stdCutoff x.1) • c⟫)
    (h2 : ∀ x, (p.2 : C(S¹, V)) x = (-2 : ℝ) • c) (j : Fin n) :
    (valCLM k hδ (dOpC b J k hδ hS hs isCutoff_stdCutoff p j) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ⟪b j, (2 : ℝ) • dbarS J.J (fun t => S₀ (t : S¹)) h x⟫ := by
  have hd := fun j => CylClass.fderiv_aux hk (CylClass.clm hh (innerSL ℝ (b j))) hδ (p.1 j) (h1 j)
  have e0 : ∀ (j : Fin n) (x v : ℝ × ℝ), fderiv ℝ (fun x => innerSL ℝ (b j) (h x + (2 * stdCutoff x.1) • c)) x v =
      ⟪b j, fderiv ℝ h x v + (2 * deriv stdCutoff x.1 * v.1) • c⟫ := fun j x v => by
    refine (CylClass.fderiv_clm (by omega) hh (innerSL ℝ (b j)) x v).symm.trans ?_
    rw [AsymClass.fderiv_eq (by omega) hh]; rfl
  have a1 : ∀ᵐ x ∂cyl, ∀ j, (valCLM k hδ (dsH k hδ (p.1 j)) : ℝ × ℝ → ℝ) x = ⟪b j, fderiv ℝ h x (1, 0) + (2 * deriv stdCutoff x.1) • c⟫ := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [(hd j).1] with x hx
    refine hx.trans ((e0 j x _).trans ?_); simp
  have a2 : ∀ᵐ x ∂cyl, ∀ j, (valCLM k hδ (dtH k hδ (p.1 j)) : ℝ × ℝ → ℝ) x = ⟪b j, fderiv ℝ h x (0, 1)⟫ := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [(hd j).2] with x hx
    refine hx.trans ((e0 j x _).trans ?_); simp
  have a3 : ∀ᵐ x ∂cyl, ∀ l, (valCLM k hδ (mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l))) : ℝ × ℝ → ℝ) x =
      matS b S₀ j l x * ⟪b l, h x + (2 * stdCutoff x.1) • c⟫ := by
    refine ae_all_iff.2 fun l => ?_
    filter_upwards [val_mulF (isCoef_matS hs j l) (lowH k hδ (p.1 l)), h1 l] with x hx h3
    rw [hx, val_lowH, h3]
  have a4 := val_kerL (b := b) (hδ := hδ) (m := k) hs isCutoff_stdCutoff p.2 j
  have a5 : ∀ᵐ x ∂cyl, ∀ l, (valCLM k hδ (matJ b J j l • dtH k hδ (p.1 l) + mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l))) :
      ℝ × ℝ → ℝ) x = matJ b J j l * (valCLM k hδ (dtH k hδ (p.1 l)) : ℝ × ℝ → ℝ) x +
        (valCLM k hδ (mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l))) : ℝ × ℝ → ℝ) x := by
    refine ae_all_iff.2 fun l => ?_
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (matJ b J j l • valCLM k hδ (dtH k hδ (p.1 l)))
      (valCLM k hδ (mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l)))),
      Lp.coeFn_smul (matJ b J j l) (valCLM k hδ (dtH k hδ (p.1 l)))] with x h3 h4
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
  have a6 := saG_val_sum hδ Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun l => matJ b J j l • dtH k hδ (p.1 l) + mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l))) (fun l => ae_eq_refl _)
  rw [dOpC_apply, Pi.add_apply, dOp_apply, tOp_apply, map_add, map_add]
  simp only [one_smul, one_mul] at a6
  filter_upwards [a1, a2, a3, a4, a5, a6, Lp.coeFn_add (valCLM k hδ (dsH k hδ (p.1 j)) + valCLM k hδ (∑ l,
      (matJ b J j l • dtH k hδ (p.1 l) + mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l)))))
      (valCLM k hδ (kerL b J k hδ hs isCutoff_stdCutoff p.2 j)),
    Lp.coeFn_add (valCLM k hδ (dsH k hδ (p.1 j))) (valCLM k hδ (∑ l,
      (matJ b J j l • dtH k hδ (p.1 l) + mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l)))))]
    with x a1 a2 a3 a4 a5 a6 a7 a8
  rw [a7, Pi.add_apply, a8, Pi.add_apply, a1, a4]
  refine (congrArg₂ (· + ·) (congrArg _ a6) rfl).trans ?_
  have e1 : ∀ l, (H.val (matJ b J j l • dtH k hδ (p.1 l) + mulF k hδ (matS b S₀ j l) (isCoef_matS hs j l) (lowH k hδ (p.1 l))) : ℝ × ℝ → ℝ) x =
      matJ b J j l * ⟪b l, fderiv ℝ h x (0, 1)⟫ + matS b S₀ j l x * ⟪b l, h x + (2 * stdCutoff x.1) • c⟫ := fun l => by
    refine (a5 l).trans ?_
    rw [a2, a3]
  have e2 : ∑ l, matJ b J j l * ⟪b l, fderiv ℝ h x (0, 1)⟫ = _ := inner_clm b J.J j _
  have e3 : ∑ l, matS b S₀ j l x * ⟪b l, h x + (2 * stdCutoff x.1) • c⟫ = _ := inner_clm b (S₀ (x.2 : S¹)) j _
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_add_distrib, e2, e3, cutK, h2, map_add, map_smul, hc, smul_zero, add_zero]
  simp only [dbarS, dbarC, inner_add_right, real_inner_smul_right]
  ring

end Coord

/-! ## 2. The class -/

section Class

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The rotations of a loop. -/
def loopRot (S₀ : C(S¹, V →L[ℝ] V)) : Set (ℝ → V →L[ℝ] V) := {S | ∃ r : ℝ, S = fun t => S₀ ((t + r : ℝ) : S¹)}

variable {ι : Type*} {k : ℕ} {δ ρ : ℝ} {J : ComplexStr V} {S₀ : C(S¹, V →L[ℝ] V)} {pr : V →L[ℝ] V}

theorem uniSmooth_loopRot (hs : IsLoopSmooth S₀) : UniSmooth (fun _ _ => 1) fun (S : loopRot S₀) (x : ℝ × ℝ) => S.1 x.2 := by
  have h1 : UniSmooth (fun _ _ => 1) fun (_ : Unit) (x : ℝ × ℝ) => S₀ (x.2 : S¹) := by
    refine ⟨fun _ => hs.comp contDiff_snd, fun _ s t => by simp only [AddCircle.coe_add_period], fun n => ?_⟩
    have hf : ContDiff ℝ ∞ fun x : ℝ × ℝ => S₀ (x.2 : S¹) := hs.comp contDiff_snd
    have hc : Continuous fun x : ℝ × ℝ => ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => S₀ (x.2 : S¹)) x‖ :=
      (hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      (f := fun t : ℝ => ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => S₀ (x.2 : S¹)) (0, t)‖)
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨C, fun _ x => ?_⟩
    rw [mul_one]
    have e : iteratedFDeriv ℝ n (fun x : ℝ × ℝ => S₀ (x.2 : S¹)) x = iteratedFDeriv ℝ n (fun x : ℝ × ℝ => S₀ (x.2 : S¹)) (0, Int.fract x.2) := by
      have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x : ℝ × ℝ => S₀ (x.2 : S¹)) n (x.1, (⌊x.2⌋ : ℝ)) (0, Int.fract x.2)
      have h3 : (fun z : ℝ × ℝ => S₀ ((z + (x.1, (⌊x.2⌋ : ℝ))).2 : S¹)) = fun z => S₀ (z.2 : S¹) := funext fun z => by
        congr 1
        change ((z.2 + (⌊x.2⌋ : ℝ) : ℝ) : S¹) = _
        rw [AddCircle.coe_add]
        have : (((⌊x.2⌋ : ℤ) : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊x.2⌋, by simp⟩
        rw [this, add_zero]
      rw [h3] at h2
      rw [h2]
      congr 1
      ext <;> simp
    rw [e]
    exact hC ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  choose r hr using fun S : loopRot S₀ => S.2
  have h2 := (h1.reindex fun _ : loopRot S₀ => ()).comp_affine (Or.inl rfl) fun S => ((0 : ℝ), r S)
  refine cast (congrArg₂ _ rfl (funext fun S => funext fun x => ?_)) h2
  rw [hr S]
  simp [add_comm]

/-- Translations in `t`. -/
theorem uniCyl_shift {F : ι → ℝ × ℝ → V} (hF : UniCyl k δ F) (hδ : 0 ≤ δ) (r : ι → ℝ) :
    UniCyl k δ fun i x => F i (x + (0, r i)) := by
  refine (hF.smul_affine hδ (Or.inl rfl) (fun i => ((0 : ℝ), r i)) (UniSmooth.const (c := fun _ : ι => (1 : ℝ)) (C := 1) fun _ => by simp)
    (fun _ _ => zero_le_one) (K := 1) fun i x => ?_).congr fun i x => ?_
  · simp [wt]
  · rw [one_smul, one_smul, add_comm]

/-- **The equation for one loop**, for a family of right sides. -/
theorem exists_sol_symm (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hρ : ∀ μ ∈ specSet (asymOp J S₀), μ ≠ 0 → ρ ≤ |μ|)
    (hker : ∀ κ ∈ kerLoops J S₀, ∀ x, κ x = κ 0 ∧ pr (κ 0) = κ 0) (hpr : ∀ x v, S₀ x (pr v) = 0)
    (h0 : 0 < δ) (h1 : δ < ρ) (hk : 2 ≤ k) {G : ι → ℝ × ℝ → V} (hG : UniCyl k δ G) :
    ∃ (c : ι → V) (h : ι → ℝ × ℝ → V), (∀ i, pr (c i) = c i) ∧ (∀ i p, dbarS J.J (fun t => S₀ (t : S¹)) (h i) p = G i p) ∧
      (∃ C, ∀ i, ‖c i‖ ≤ C) ∧ UniCyl (k + 1) δ fun i p => h i p + (2 * stdCutoff p.1) • c i := by
  have hgap : ∀ μ ∈ specSet (asymOp J S₀), |μ| ≤ δ → μ = 0 := fun μ hμ hle => by
    by_contra hne
    linarith [hρ μ hμ hne]
  let b := stdOrthonormalBasis ℝ V
  let Φ := dIsoC b k h0 hgap hS hs isCutoff_stdCutoff
  choose C hC using fun j => hG.cls (innerSL ℝ (b j))
  choose hδ g hg hgn using hC
  let p := fun i => Φ.symm fun j => (2 : ℝ) • g j i
  have hp : ∀ i, dOpC b J k h0.le hS hs isCutoff_stdCutoff (p i) = fun j => (2 : ℝ) • g j i := fun i => Φ.apply_symm_apply _
  let M := ‖(Φ.symm : (Fin (finrank ℝ V) → H k h0.le) →L[ℝ] ((Fin (finrank ℝ V) → H (k + 1) h0.le) × kerLoops J S₀))‖ * (2 * ∑ j, |C j|)
  have hpn : ∀ i, ‖p i‖ ≤ M := fun i => by
    refine ((Φ.symm : (Fin (finrank ℝ V) → H k h0.le) →L[ℝ] ((Fin (finrank ℝ V) → H (k + 1) h0.le) × kerLoops J S₀)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))).2 fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg two_pos.le]
    refine mul_le_mul_of_nonneg_left (((hgn j i).trans (le_abs_self _)).trans ?_) two_pos.le
    exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  -- the representatives
  let r : ι → ℝ × ℝ → V := fun i x => ∑ j, gwIsoQ_repH (inclH h0.le h0.le (show 2 ≤ k + 1 by omega) le_rfl ((p i).1 j)) x • b j
  have hri : ∀ i j x, ⟪b j, r i x⟫ = gwIsoQ_repH (inclH h0.le h0.le (show 2 ≤ k + 1 by omega) le_rfl ((p i).1 j)) x := fun i j x => by
    simp only [r, inner_sum, real_inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hra : ∀ i j, (valCLM (k + 1) h0.le ((p i).1 j) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ⟪b j, r i x⟫ := fun i j => by
    have h2 := gwIsoQ_repH_ae (inclH h0.le h0.le (show 2 ≤ k + 1 by omega) le_rfl ((p i).1 j))
    have e : H.val (inclH h0.le h0.le (show 2 ≤ k + 1 by omega) le_rfl ((p i).1 j)) = valCLM (k + 1) h0.le ((p i).1 j) :=
      valCLM_inclH h0.le h0.le (show 2 ≤ k + 1 by omega) le_rfl ((p i).1 j)
    rw [e] at h2
    simp only [hri]
    exact h2
  have hru : UniCyl (k + 1) δ r := by
    refine uniCyl_of_inner b (fun i => ?_) (fun i s t => ?_) h0.le fun j => ⟨M, fun i => ⟨h0.le, (p i).1 j, hra i j, ?_⟩⟩
    · exact continuous_finsetSum _ fun j _ => (gwIsoQ_repH_continuous _).smul continuous_const
    · simp only [r, gwIsoQ_repH_per]
    · exact ((norm_le_pi_norm (p i).1 j).trans (norm_fst_le (p i))).trans (hpn i)
  let v : ι → V := fun i => ((p i).2 : C(S¹, V)) 0
  let c : ι → V := fun i => (-(1 / 2) : ℝ) • v i
  let h : ι → ℝ × ℝ → V := fun i x => r i x - (2 * stdCutoff x.1) • c i
  have hv : ∀ i x, ((p i).2 : C(S¹, V)) x = (-2 : ℝ) • c i := fun i x => by
    rw [(hker _ (p i).2.2 x).1, smul_smul]; norm_num [v]
  have hcp : ∀ i, pr (c i) = c i := fun i => by rw [map_smul, (hker _ (p i).2.2 0).2]
  have hrh : ∀ i x, h i x + (2 * stdCutoff x.1) • c i = r i x := fun i x => sub_add_cancel _ _
  have hh : ∀ i, AsymClass (k + 1) δ (c i) (h i) := fun i => (hru.member i).congr' fun x => (hrh i x).symm
  refine ⟨c, h, hcp, fun i => ?_, ⟨1 / 2 * M, fun i => ?_⟩, hru.congr fun i x => (hrh i x).symm⟩
  · have key : ∀ j, (fun x => ⟪b j, (2 : ℝ) • dbarS J.J (fun t => S₀ (t : S¹)) (h i) x⟫) = fun x => 2 * ⟪b j, G i x⟫ := fun j => by
      have hh3 := (hh i).mono (show 3 ≤ k + 1 by omega) h0.le le_rfl
      have hS0 : Continuous fun x : ℝ × ℝ => S₀ (x.2 : S¹) := (hs.comp contDiff_snd).continuous
      have hhc : Continuous (h i) := (AsymClass.contDiff_one le_rfl hh3).continuous
      have hhp : ∀ s t, h i (s, t + 1) = h i (s, t) := fun s t => by simpa using CylClass.per (hh i) s t
      refine gwIsoQ_rep_unique ?_ (continuous_const.mul (continuous_const.inner (hG.cont i))) (fun s t => ?_) (fun s t => by simp only [hG.per]) ?_
      · exact continuous_const.inner (((dbarC_continuous le_rfl J.J hh3).add ((hS0.clm_apply hhc).const_smul (1 / 2 : ℝ))).const_smul (2 : ℝ))
      · simp only [dbarS, dbarC_per J.J hh3, hhp, AddCircle.coe_add_period]
      · refine (dOpC_ae (b := b) (J := J) hk hS hs (hh i) (fun x => by rw [← hcp, hpr]) (p i) (fun j => ?_) (hv i) j).symm.trans ?_
        · refine (hra i j).trans (Eventually.of_forall fun x => ?_)
          exact congrArg (fun w => ⟪b j, w⟫) (hrh i x).symm
        · rw [hp]
          filter_upwards [val_smul_ae (2 : ℝ) (g j i), hg j i] with x h2 h3
          exact h2.trans (congrArg (2 * ·) h3)
    intro x
    refine ext_coord b fun j => ?_
    have h4 := congrFun (key j) x
    simp only [real_inner_smul_right] at h4
    exact mul_left_cancel₀ two_ne_zero h4
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left (((ContinuousMap.norm_coe_le_norm _ _).trans ?_).trans (hpn i)) (by norm_num)
    exact norm_snd_le (p i)

/-- Uniqueness for one loop. -/
theorem sol_unique_symm (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hpr : ∀ x v, S₀ x (pr v) = 0)
    (h0 : 0 < δ) {c : V} {h : ℝ × ℝ → V} (hc : pr c = c) (hh : AsymClass 3 δ c h)
    (he : ∀ p, dbarS J.J (fun t => S₀ (t : S¹)) h p = 0) : h = 0 ∧ c = 0 := by
  let b := stdOrthonormalBasis ℝ V
  have hS0 : ∀ x, S₀ x c = 0 := fun x => by rw [← hc, hpr]
  choose hδ a ha using fun j => hh.cls (innerSL ℝ (b j))
  let κ : kerLoops J S₀ := ⟨ContinuousMap.const _ ((-2 : ℝ) • c), fun t => by
    simp only [ContinuousMap.const_apply, map_smul, hS0, zero_smul, smul_zero, add_zero, map_zero]
    exact hasDerivAt_const _ _⟩
  have h2 := fun j => dOpC_ae (b := b) (J := J) (k := 2) (hδ := h0.le) le_rfl hS hs hh hS0 (a, κ) (fun j => ha j) (fun x => rfl) j
  have h3 : dOpC b J 2 h0.le hS hs isCutoff_stdCutoff (a, κ) = 0 := funext fun j => H.ext_ae ((h2 j).trans (by
    rw [Pi.zero_apply, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    rw [hx, he, smul_zero, inner_zero_right]; rfl))
  have h4 := dOpC_injective h0 hS hs isCutoff_stdCutoff (h3.trans (map_zero _).symm)
  have h5 : c = 0 := by
    have : (-2 : ℝ) • c = 0 := DFunLike.congr_fun (congrArg Subtype.val (congrArg Prod.snd h4)) 0
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  refine ⟨funext fun x => ?_, h5⟩
  subst h5
  refine ext_coord b fun j => ?_
  have h6 : (fun x => ⟪b j, h x⟫) = fun _ => 0 := by
    have hhp : ∀ s t, h (s, t + 1) = h (s, t) := fun s t => by simpa using CylClass.per hh s t
    refine gwIsoQ_rep_unique (continuous_const.inner (AsymClass.contDiff_one le_rfl hh).continuous) continuous_const
      (fun s t => by simp only [hhp]) (fun _ _ => rfl) ?_
    have h7 := ha j
    rw [show a j = 0 from congrFun (congrArg Prod.fst h4) j] at h7
    filter_upwards [h7, val_zero_ae (k := 3) (hd := h0.le)] with x h8 h9
    have h10 : ((0 : H 3 h0.le).val : ℝ × ℝ → ℝ) x = 0 := h9
    rw [show ((0 : H 3 h0.le).val : ℝ × ℝ → ℝ) x = _ from h8] at h10
    simpa using h10
  rw [Pi.zero_apply, inner_zero_right]
  exact congrFun h6 x

/-- **The rotations of a symmetric loop form a class**, if the kernel of `A = -J ∂_t - S₀` consists of the constants in the image of the projection `pr` and
`|μ| ≥ ρ` for the points `μ ≠ 0` of the spectrum. -/
theorem loopClass_of_symm (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hρ0 : 0 < ρ) (hρ : ∀ μ ∈ specSet (asymOp J S₀), μ ≠ 0 → ρ ≤ |μ|)
    (hpp : ∀ v, pr (pr v) = pr v) (hker : ∀ κ ∈ kerLoops J S₀, ∀ x, κ x = κ 0 ∧ pr (κ 0) = κ 0) (hpr : ∀ x v, S₀ x (pr v) = 0) :
    LoopClass J.J pr ρ (loopRot S₀) where
  J_sq := J.sq
  ρ_pos := hρ0
  pr_pr := hpp
  smooth := uniSmooth_loopRot hs
  S_pr := by rintro _ ⟨r, rfl⟩ t v; exact hpr _ v
  rot := by
    rintro _ ⟨r, rfl⟩ r'
    exact ⟨r' + r, funext fun t => by simp only [add_assoc]⟩
  unique := by
    rintro _ ⟨r, rfl⟩ δ h0 h1 c h hc hh he
    have h2 : AsymClass 3 δ c fun x => h (x + (0, -r)) := by
      have := (uniCyl_shift (CylClass.uni hh) h0.le fun _ => -r).member ()
      exact this.congr' fun x => by simp
    have h3 := sol_unique_symm (J := J) hS hs hpr h0 hc h2 fun p => by
      have h4 := dbarS_shift J.J (fun t => S₀ ((t + r : ℝ) : S¹)) h (0, -r) p
      simp only [neg_add_cancel_right] at h4
      rw [h4, he]
    refine ⟨funext fun x => ?_, h3.2⟩
    have h5 := congrFun h3.1 (x + (0, r))
    have e : x + (0, r) + (0, -r) = x := by ext <;> simp
    rw [e] at h5
    exact h5
  exists_sol := by
    intro κ S G k δ h0 h1 hk hG
    choose r hr using fun i => (S i).2
    obtain ⟨c, h, h2, h3, h4, h5⟩ := exists_sol_symm (J := J) hS hs hρ hker hpr h0 h1 hk (uniCyl_shift hG h0.le fun i => -r i)
    refine ⟨c, fun i x => h i (x + (0, r i)), h2, fun i p => ?_, h4, (uniCyl_shift h5 h0.le r).congr fun i x => by simp⟩
    have h6 := dbarS_shift J.J (fun t => S₀ (t : S¹)) (h i) (0, r i) p
    rw [hr i]
    refine h6.trans ?_
    rw [h3]
    congr 1
    ext <;> simp

end Class

/-! ## 3. Reflections and unions -/

namespace LoopClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J pr : E →L[ℝ] E} {ρ : ℝ} {𝒮 𝒮' : Set (ℝ → E →L[ℝ] E)}

/-- The loops `-S(-t)`. -/
def _root_.SFT.Fredholm.reflSet (𝒮 : Set (ℝ → E →L[ℝ] E)) : Set (ℝ → E →L[ℝ] E) := {S | (fun t => -S (-t)) ∈ 𝒮}

theorem reflect (H : LoopClass J pr ρ 𝒮) : LoopClass J pr ρ (reflSet 𝒮) where
  J_sq := H.J_sq
  ρ_pos := H.ρ_pos
  pr_pr := H.pr_pr
  smooth := by
    have h := ((H.smooth.reindex fun S : reflSet 𝒮 => (⟨_, S.2⟩ : 𝒮)).comp_affine (Or.inr rfl) fun _ => 0).clm
      (-ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    refine cast (congrArg₂ _ rfl (funext fun S => funext fun x => ?_)) h
    simp
  S_pr S hS t v := by
    have := H.S_pr _ hS (-t) v
    simpa using this
  rot S hS r := by
    have h := H.rot _ hS (-r)
    refine cast (congrArg (· ∈ 𝒮) (funext fun t => ?_)) h
    simp only [neg_add, neg_neg]
  unique S hS δ h0 h1 c h hc hh he := by
    have h2 := (show IsLoopSol J S pr (fun _ => 0) (c, h) from ⟨hc, δ, h0, hh, he⟩).reflect fun t v => by
      have := H.S_pr _ hS (-t) v
      simpa using this
    have h3 := H.eq_zero hS h2
    have h4 : c = 0 := congrArg Prod.fst h3
    refine ⟨funext fun p => ?_, h4⟩
    have h5 := congrFun (congrArg Prod.snd h3) (-p)
    simpa [h4] using h5
  exists_sol := by
    intro κ S G k δ h0 h1 hk hG
    have hG' : UniCyl k δ fun i p => G i (-p) := (hG.smul_affine h0.le (Or.inr rfl) (fun _ => 0)
      (UniSmooth.const (c := fun _ : κ => (1 : ℝ)) (C := 1) fun _ => by simp) (fun _ _ => zero_le_one) (K := 1)
      fun i x => by simp [wt]).congr fun i x => by simp
    obtain ⟨c, h, h2, h3, h4, h5⟩ := H.exists_sol (fun i => (⟨_, (S i).2⟩ : 𝒮)) h0 h1 hk hG'
    have h6 : ∀ i, IsLoopSol J (S i).1 pr (G i) (c i, fun p => -h i (-p) - (2 : ℝ) • c i) := fun i => by
      have h7 := (show IsLoopSol J (fun t => -(S i).1 (-t)) pr (fun p => G i (-p)) (c i, h i) from
        ⟨h2 i, δ, h0, (h5.member i).mono (by omega) h0.le le_rfl, h3 i⟩).reflect fun t v => H.S_pr _ (S i).2 t v
      simp only [neg_neg] at h7
      exact h7
    refine ⟨c, fun i p => -h i (-p) - (2 : ℝ) • c i, h2, fun i => (h6 i).eqn, h4, ?_⟩
    refine (h5.smul_affine h0.le (Or.inr rfl) (fun _ => 0) (UniSmooth.const (c := fun _ : κ => (-1 : ℝ)) (C := 1) fun _ => by simp)
      (fun _ _ => zero_le_one) (K := 1) fun i x => by simp [wt]).congr fun i x => ?_
    have e : (0 : ℝ × ℝ) + (-1 : ℝ) • x = -x := by simp
    rw [e, Prod.fst_neg, stdCutoff_neg]
    module

theorem union (H : LoopClass J pr ρ 𝒮) (H' : LoopClass J pr ρ 𝒮') : LoopClass J pr ρ (𝒮 ∪ 𝒮') where
  J_sq := H.J_sq
  ρ_pos := H.ρ_pos
  pr_pr := H.pr_pr
  smooth := by
    refine ⟨fun S => ?_, fun S => ?_, fun n => ?_⟩
    · rcases S with ⟨S, hS | hS⟩
      exacts [H.smooth.smooth ⟨S, hS⟩, H'.smooth.smooth ⟨S, hS⟩]
    · rcases S with ⟨S, hS | hS⟩
      exacts [H.smooth.per ⟨S, hS⟩, H'.smooth.per ⟨S, hS⟩]
    · obtain ⟨C, hC⟩ := H.smooth.bound n
      obtain ⟨C', hC'⟩ := H'.smooth.bound n
      refine ⟨max C C', fun S x => ?_⟩
      rcases S with ⟨S, hS | hS⟩
      · exact (hC ⟨S, hS⟩ x).trans (by simp)
      · exact (hC' ⟨S, hS⟩ x).trans (by simp)
  S_pr S hS := hS.elim (H.S_pr S) (H'.S_pr S)
  rot S hS r := hS.imp (fun h => H.rot S h r) fun h => H'.rot S h r
  unique S hS := hS.elim (H.unique S) (H'.unique S)
  exists_sol := by
    intro κ S G k δ h0 h1 hk hG
    have hb : ∀ (𝒯 : Set (ℝ → E →L[ℝ] E)), LoopClass J pr ρ 𝒯 → ∃ (C : ℝ), ∀ i, (S i).1 ∈ 𝒯 → ‖(loopSol J (S i).1 pr (G i)).1‖ ≤ C := fun 𝒯 HT => by
      obtain ⟨C, hC⟩ := (HT.uniCyl_loopSol h0 h1 hk (S := fun i : {i // (S i).1 ∈ 𝒯} => (S i.1).1) (fun i => i.2) (hG.reindex fun i => i.1)).1
      exact ⟨C, fun i hi => hC ⟨i, hi⟩⟩
    obtain ⟨C, hC⟩ := hb _ H
    obtain ⟨C', hC'⟩ := hb _ H'
    have hs : ∀ i, IsLoopSol J (S i).1 pr (G i) (loopSol J (S i).1 pr (G i)) := fun i =>
      (S i).2.elim (fun h => (H.loopSol_spec h h0 h1 hk (hG.member i)).2) fun h => (H'.loopSol_spec h h0 h1 hk (hG.member i)).2
    refine ⟨fun i => (loopSol J (S i).1 pr (G i)).1, fun i => (loopSol J (S i).1 pr (G i)).2, fun i => (hs i).1, fun i => (hs i).eqn,
      ⟨max C C', fun i => (S i).2.elim (fun h => (hC i h).trans (le_max_left _ _)) fun h => (hC' i h).trans (le_max_right _ _)⟩, ?_⟩
    refine UniCyl.of_cover (κ := Bool) (I := fun c => {i // (S i).1 ∈ cond c 𝒮 𝒮'}) (fun _ i => i.1) (fun i => ?_) fun c => ?_
    · exact (S i).2.elim (fun h => ⟨true, ⟨i, h⟩, rfl⟩) fun h => ⟨false, ⟨i, h⟩, rfl⟩
    · cases c
      · exact (H'.uniCyl_loopSol h0 h1 hk (S := fun i : {i // (S i).1 ∈ 𝒮'} => (S i.1).1) (fun i => i.2) (hG.reindex fun i => i.1)).2
      · exact (H.uniCyl_loopSol h0 h1 hk (S := fun i : {i // (S i).1 ∈ 𝒮} => (S i.1).1) (fun i => i.2) (hG.reindex fun i => i.1)).2

/-- A smaller bound for the weights. -/
theorem mono (H : LoopClass J pr ρ 𝒮) {ρ' : ℝ} (h0 : 0 < ρ') (h : ρ' ≤ ρ) : LoopClass J pr ρ' 𝒮 :=
  { H with
    ρ_pos := h0
    unique := fun S hS δ h1 h2 => H.unique S hS δ h1 (h2.trans_le h)
    exists_sol := fun S _ _ _ h1 h2 => H.exists_sol S h1 (h2.trans_le h) }

end LoopClass

/-! ## 4. The operator over a periodic orbit -/

section Orbit

open scoped Manifold
open SFT.Orbit

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (F) in
/-- The projection of `ℂ ⊕ F` onto `ℂ ⊕ 0`. -/
def prC : SumV F →L[ℝ] SumV F := sumMap 1 0

/-- **The model**: a symmetric loop `S` on `F` with `|μ| ≥ ρ` on the spectrum of `-J₀ ∂_t - S`, `ρ ≤ 2π`. -/
theorem loopClass_sum {J₀ : ComplexStr F} {S : C(S¹, F →L[ℝ] F)} (hS : IsSymm S) (hs : IsLoopSmooth S) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 2 * π)
    (h : ∀ μ ∈ specSet (asymOp J₀ S), ρ ≤ |μ|) : LoopClass (sumCS J₀).J (prC F) ρ (loopRot (sumS S) ∪ reflSet (loopRot (sumS S))) := by
  have hz : (0 : ℝ) ∉ specSet (asymOp J₀ S) := fun h2 => by
    have := h 0 h2; rw [abs_zero] at this; linarith
  have H := loopClass_of_symm (J := sumCS J₀) (S₀ := sumS S) (pr := prC F) (isSymm_sumS hS) (isLoopSmooth_sumS hs) h0 (fun μ hμ hne => by
    by_contra hlt
    push Not at hlt
    exact hne (spec_sum (hlt.trans_le h1) (fun ν hν => hlt.trans_le (h ν hν)) μ hμ le_rfl))
    (fun v => by apply sumV_ext <;> simp [prC, sumE_sumMap])
    (fun κ hκ x => by
      obtain ⟨z, rfl⟩ := eq_cstLoop hz hκ
      exact ⟨rfl, by apply sumV_ext <;> simp [prC, sumE_sumMap, sumE_cstLoop]⟩)
    fun x v => by apply sumV_ext <;> simp [prC, sumE_sumMap, sumE_sumS]
  exact H.union H.reflect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {φ : StdCoord J} {P : PeriodicOrbit E Q}

/-- **The loops over a non-degenerate periodic orbit** `P`, in special coordinates: the rotations of `0 ⊕ (-k J₀ B(k t))`, and their reflections. The kernel is
`ℂ ⊕ 0`; `ρ ≤ 2π`, and `|μ| ≥ ρ` on the spectrum of the asymptotic operator.  The bounds hold for all phases. -/
theorem loopClass_orbit_of_spec (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {ρ : ℝ} (h0 : 0 < ρ) (h : ∀ μ ∈ jSpectrum J P, ρ ≤ |μ|) (h1 : ρ ≤ 2 * π) :
    LoopClass (sumCS (stdCS (n - 1))).J (prC (StdE (n - 1))) ρ (loopRot (asymS φ P) ∪ reflSet (loopRot (asymS φ P))) :=
  loopClass_sum (isSymm_skewLoop (isSymmLoop_asymLoop hP hφ)) (isLoopSmooth_skewLoop φ P) h0 h1 fun μ hμ => by
    rw [asymOp_skewLoop, ← jSpectrum_eq hP hφ] at hμ
    exact h μ hμ

theorem _root_.SFT.IsAdmissibleWeight.le_abs {ρ : ℝ} (hρ : IsAdmissibleWeight J P ρ) {μ : ℝ} (hμ : μ ∈ jSpectrum J P) : ρ ≤ |μ| := by
  by_contra hle
  exact (eq_empty_iff_forall_notMem.1 hρ.2) μ ⟨hμ, abs_le.1 (not_le.1 hle).le⟩

/-- The same for an admissible weight `ρ ≤ 2π`. -/
theorem loopClass_orbit (hP : IsReebOrbit H P) (hφ : φ.IsFor P) {ρ : ℝ} (hρ : IsAdmissibleWeight J P ρ) (h1 : ρ ≤ 2 * π) :
    LoopClass (sumCS (stdCS (n - 1))).J (prC (StdE (n - 1))) ρ (loopRot (asymS φ P) ∪ reflSet (loopRot (asymS φ P))) :=
  loopClass_orbit_of_spec hP hφ hρ.1 (fun _ => hρ.le_abs) h1

/-- **The supremum of a sequence of admissible weights**: it bounds the spectrum from below, and it is larger than all the weights. -/
theorem exists_sup_weight {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hm : StrictMono δ) (h1 : ∀ m, δ m < 2 * π) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 2 * π ∧ (∀ m, δ m < ρ) ∧ ∀ c, (∀ m, δ m ≤ c) → ρ ≤ c := by
  have hb : BddAbove (range δ) := ⟨2 * π, by rintro _ ⟨m, rfl⟩; exact (h1 m).le⟩
  have h2 : ∀ m, δ m < ⨆ m, δ m := fun m => (hm (Nat.lt_succ_self m)).trans_le (le_ciSup hb (m + 1))
  exact ⟨⨆ m, δ m, h0.trans (h2 0), ciSup_le fun m => (h1 m).le, h2, fun c hc => ciSup_le hc⟩

end Orbit

end SFT.Fredholm

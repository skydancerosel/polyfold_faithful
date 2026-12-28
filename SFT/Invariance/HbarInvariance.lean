import SFT.Hamiltonian.HbarHomology
import SFT.Invariance.GeometricExample
import SFT.Invariance.NormalConjugation

/-!
# The invariance of the homology over `ħ`: the algebra

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2–2.6. The homology of `[H, ·]` is taken on the algebra `W₊` with the powers `ħ^g`, `g ≥ 0`, only. This file has the algebraic part of its invariance: for `U = :e^F:` with `H₀ U = U H₁` the conjugation by `U` gives an isomorphism of these homology rings.

* `OddDer.homologyEquiv`: an isomorphism of rings which commutes with the differentials gives an isomorphism of the homology rings.
* `OddDer.homologyEquiv_parity`: it preserves the parity, if the isomorphism of the rings does.
* `WHat.posConj`: the automorphism `f ↦ U⁻¹ f U` of `W₊`; `WHat.posConj_D`: it carries `[H₀, ·]` to `[H₁, ·]`.
* **`WHat.hbarHomologyEquiv`**: the isomorphism, linear over the polynomials in `ħ` with real powers of `T`; `WHat.hbarHomologyEquiv_cls`: its values on the classes of cocycles; `WHat.hbarHomologyEquiv_parity`: it preserves the parity.
* **`WHat.ExpRel M₀ h₀ h₁`**: there is a series `F` with monomials in `M₀` such that `H₀ U = U H₁` for `U = :e^F:`, and the monomials of `H₀`, `H₁` lie in `M₀`; `WHat.ExpRel.isoOverHbar`: then the homology rings are isomorphic.
* `WHat.expData_plane`, `WHat.expData_mo`, `WHat.expData_odd`: series `F` with the conditions `ExpData`, one of them in odd letters. **`WHat.exampleHbarIso`**: all hypotheses hold with `F ≠ 0` and `H₁ ≠ H₀` (`WHat.planeN_ne_zero`, `WHat.exampleHbar_ne`).

**What is not proved.** The isomorphism depends on `F`, and nothing is said on its uniqueness. That the count of the curves in a cobordism has the form `:e^F:` is a statement on the choice of the perturbation and is not treated here.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl

open scoped NNReal

/-! ## 1. Isomorphic odd derivations -/

/-- **An isomorphism of rings which commutes with the differentials gives an isomorphism of the homology rings.** -/
def OddDer.homologyEquiv {A B : Type*} [Ring A] [Ring B] {π : Parity A} {π' : Parity B} (d : OddDer π) (d' : OddDer π') (φ : A ≃+* B) (hφ : ∀ f, φ (d.D f) = d'.D (φ f)) : d.homology ≃+* d'.homology :=
  have hφ' : ∀ f, φ.symm (d'.D f) = d.D (φ.symm f) := fun f => by rw [RingEquiv.symm_apply_eq, hφ, RingEquiv.apply_symm_apply]
  { d.homologyMap d' (φ : A →+* B) hφ with
    invFun := d'.homologyMap d (φ.symm : B →+* A) hφ'
    left_inv := fun x => by
      obtain ⟨z, rfl⟩ := d.cls_surjective x
      exact congrArg d.cls (Subtype.ext (φ.symm_apply_apply z.1))
    right_inv := fun x => by
      obtain ⟨z, rfl⟩ := d'.cls_surjective x
      exact congrArg d'.cls (Subtype.ext (φ.apply_symm_apply z.1)) }

theorem OddDer.homologyEquiv_cls {A B : Type*} [Ring A] [Ring B] {π : Parity A} {π' : Parity B} (d : OddDer π) (d' : OddDer π') (φ : A ≃+* B) (hφ : ∀ f, φ (d.D f) = d'.D (φ f)) (z : d.cocycles) (z' : d'.cocycles) (h : φ z = z') :
    d.homologyEquiv d' φ hφ (d.cls z) = d'.cls z' := congrArg d'.cls (Subtype.ext h)

/-- The isomorphism of the homology rings preserves the parity, if the isomorphism of the rings does. -/
theorem OddDer.homologyEquiv_parity {A B : Type*} [Ring A] [Ring B] {π : Parity A} {π' : Parity B} (d : OddDer π) (d' : OddDer π') (φ : A ≃+* B) (hφ : ∀ f, φ (d.D f) = d'.D (φ f)) (hσ : ∀ f, φ (π.σ f) = π'.σ (φ f)) (x : d.homology) :
    d.homologyEquiv d' φ hφ (d.homologyParity.σ x) = d'.homologyParity.σ (d.homologyEquiv d' φ hφ x) := by
  obtain ⟨z, rfl⟩ := d.cls_surjective x
  exact congrArg d'.cls (Subtype.ext (hσ z.1))

namespace WHat

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {M₀ : Set (Mon O)} {F : WHat V K}

/-! ## 2. The automorphism of `W₊` -/

/-- **The automorphism `f ↦ U⁻¹ f U` of the ring `W₊`**, for `U = :e^F:`. -/
def posConj (h : ExpData M₀ F) : (hbarPartWHat V K).pos ≃+* (hbarPartWHat V K).pos where
  toFun f := ⟨conj (nexpUnit h) f.1, (conj_nexpUnit_mem_iff h).2 f.2⟩
  invFun f := ⟨(conj (nexpUnit h)).symm f.1, (conj_nexpUnit_mem_iff h).1 (by rw [RingEquiv.apply_symm_apply]; exact f.2)⟩
  left_inv f := Subtype.ext ((conj (nexpUnit h)).symm_apply_apply f.1)
  right_inv f := Subtype.ext ((conj (nexpUnit h)).apply_symm_apply f.1)
  map_mul' f g := Subtype.ext (map_mul (conj (nexpUnit h)) f.1 g.1)
  map_add' f g := Subtype.ext (map_add (conj (nexpUnit h)) f.1 g.1)

theorem posConj_val (h : ExpData M₀ F) (f : (hbarPartWHat V K).pos) : (posConj h f : WHat V K) = ↑(nexpUnit h)⁻¹ * (f : WHat V K) * nexp h := by
  rw [← nexpUnit_val h]; rfl

/-- The automorphism is linear over `ħ` and `T`. -/
theorem posConj_scalar (h : ExpData M₀ F) (r : HbarT) : posConj h ((hbarPartWHat V K).scalar r) = (hbarPartWHat V K).scalar r := Subtype.ext (by
  change ↑(nexpUnit h)⁻¹ * _ * (nexpUnit h : WHat V K) = _
  rw [mul_assoc, (hbarPartWHat V K).scalar_comm_val, Units.inv_mul_cancel_left])

theorem nexpUnit_even (h : ExpData M₀ F) : (parityHat V K).σ (nexpUnit h) = nexpUnit h := by
  rw [nexpUnit_val]
  refine WHat.ext fun m => ?_
  change χ (V.mpar m) * (nexp h).1 m = (nexp h).1 m
  by_cases h0 : (nexp h).1 m = 0
  · rw [h0, mul_zero]
  · rw [h.par_nexp m h0, χ_zero, one_mul]

variable {h₀ h₁ : HbarHam (hbarPartWHat V K)}

theorem intertwines_nexp (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) : Intertwines h₀.toHam h₁.toHam (nexpUnit h) :=
  ⟨nexpUnit_even h, by rw [nexpUnit_val]; exact e⟩

/-- The automorphism carries the differential of `H₀` to that of `H₁`. -/
theorem posConj_D (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) (f : (hbarPartWHat V K).pos) : posConj h (h₀.D f) = h₁.D (posConj h f) :=
  Subtype.ext ((intertwines_nexp h e).conj_D f.1)

/-! ## 3. The isomorphism of the homology over `ħ` -/

/-- **The invariance of the homology over the powers `ħ^g`, `g ≥ 0`.** Let `F` be the generating series of the connected curves in a cobordism (`ExpData`), `U = :e^F:` its normally ordered exponential, and let `H₀ U = U H₁` for two Hamiltonians `H₀`, `H₁ ∈ ħ⁻¹ W₊`. Then `f ↦ U⁻¹ f U` is an automorphism of `W₊` which gives this isomorphism of the homology rings of `(W₊, [H₀, ·])` and `(W₊, [H₁, ·])`. It is linear over `HbarT`, the polynomials in `ħ` with real powers of `T`; here `ħ` is not inverted.

The isomorphism depends on `F`. Nothing is said on its uniqueness: whether the series `F` of two choices give the same isomorphism is not treated. -/
def hbarHomologyEquiv (h : ExpData M₀ F) (h₀ h₁ : HbarHam (hbarPartWHat V K)) (e : h₀.H * nexp h = nexp h * h₁.H) : h₀.hbarHomology ≃ₐ[HbarT] h₁.hbarHomology :=
  AlgEquiv.ofRingEquiv (f := (h₀.oddDer.homologyEquiv h₁.oddDer (posConj h) (posConj_D h e) : h₀.hbarHomology ≃+* h₁.hbarHomology)) fun r =>
    OddDer.homologyEquiv_cls _ _ _ _ _ _ (posConj_scalar h r)

/-- On the class of a cocycle `z` the isomorphism is the class of `U⁻¹ z U`. -/
theorem hbarHomologyEquiv_cls (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) (z : h₀.oddDer.cocycles) (z' : h₁.oddDer.cocycles) (hz : (z'.1 : WHat V K) = ↑(nexpUnit h)⁻¹ * (z.1 : WHat V K) * nexp h) :
    hbarHomologyEquiv h h₀ h₁ e (h₀.cls z) = h₁.cls z' :=
  OddDer.homologyEquiv_cls _ _ (posConj h) (posConj_D h e) z z' (Subtype.ext ((posConj_val h z.1).trans hz.symm))

/-- **The isomorphism preserves the parity.** -/
theorem hbarHomologyEquiv_parity (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) (x : h₀.hbarHomology) :
    hbarHomologyEquiv h h₀ h₁ e (h₀.hbarHomologyParity.σ x) = h₁.hbarHomologyParity.σ (hbarHomologyEquiv h h₀ h₁ e x) :=
  OddDer.homologyEquiv_parity h₀.oddDer h₁.oddDer (posConj h) (posConj_D h e) (fun f => Subtype.ext ((intertwines_nexp h e).conj_σ f.1).symm) x

/-- **Two Hamiltonians which are related by one exponential**: the monomials of `H₀` and `H₁` lie in `M₀`, and there is a series `F` with the conditions `ExpData M₀ F` such that `H₀ U = U H₁` for `U = :e^F:`. The relation says more than that the homology rings are isomorphic (`ExpRel.isoOverHbar`): it can be read in other completions of the Weyl algebra. -/
structure ExpRel (M₀ : Set (Mon O)) (h₀ h₁ : HbarHam (hbarPartWHat V K)) : Prop where
  supp₀ : ∀ m, h₀.H.1 m ≠ 0 → m ∈ M₀
  supp₁ : ∀ m, h₁.H.1 m ≠ 0 → m ∈ M₀
  exists_exp : ∃ (F : WHat V K) (h : ExpData M₀ F), h₀.H * nexp h = nexp h * h₁.H

theorem ExpRel.isoOverHbar (r : ExpRel M₀ h₀ h₁) : h₀.IsoOverHbar h₁ :=
  let ⟨_, h, e⟩ := r.exists_exp
  ⟨hbarHomologyEquiv h h₀ h₁ e, hbarHomologyEquiv_parity h e⟩

/-- The isomorphism is linear over `ħ`. -/
theorem hbarHomologyEquiv_ħ_smul (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) (x : h₀.hbarHomology) : hbarHomologyEquiv h h₀ h₁ e (HbarT.ħ • x) = HbarT.ħ • hbarHomologyEquiv h h₀ h₁ e x := map_smul _ _ _

/-- The isomorphism is linear over the powers of `T`. -/
theorem hbarHomologyEquiv_T_smul (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) (A : ℝ) (x : h₀.hbarHomology) : hbarHomologyEquiv h h₀ h₁ e (HbarT.T A • x) = HbarT.T A • hbarHomologyEquiv h h₀ h₁ e x := map_smul _ _ _

/-- The Hamiltonian `U⁻¹ H U` for `U = :e^F:`. -/
def conjHam (h : ExpData M₀ F) (h₀ : HbarHam (hbarPartWHat V K)) : HbarHam (hbarPartWHat V K) where
  toHam := h₀.toHam.conj (nexpUnit h) (nexpUnit_even h)
  mem := WHat.ħ_mul_mem_iff.2 ((conj_nexpUnit_mem_hGe_iff h).2 (WHat.ħ_mul_mem_iff.1 h₀.mem))

theorem conjHam_eq (h : ExpData M₀ F) (h₀ : HbarHam (hbarPartWHat V K)) : h₀.H * nexp h = nexp h * (conjHam h h₀).H := by
  rw [← nexpUnit_val h]; exact (h₀.toHam.intertwines_conj (nexpUnit h) (nexpUnit_even h)).eq

end WHat

/-! ## 4. An example with `F ≠ 0` and `H₁ ≠ H₀` -/

namespace WHat

variable {O : Type*} {V : Vars O} {K : ℝ≥0}

/-- **The conditions `ExpData` hold for one plane**: `F = ħ⁻¹ T^A p_o` with an even letter `o` and the area `A > 0`. -/
theorem expData_plane {o : O} (ho : ¬ V.odd o) {A : ℝ} (hA : 0 < A) : ExpData {planeMon o A} (planeN V K o A) where
  elem := elementary_plane o hA
  supp m hm := by
    classical
    rw [planeN_apply] at hm
    exact (ite_ne_right_iff.1 hm).1
  even := planeN_even ho A
  low m hm := by
    classical
    rw [planeN_apply] at hm
    rw [(ite_ne_right_iff.1 hm).1]; rfl

theorem planeN_ne_zero (o : O) (A : ℝ) : planeN V K o A ≠ 0 := fun h => by
  classical
  have h1 := congrArg (fun f : WHat V K => f.1 (planeMon o A)) h
  change (planeN V K o A).1 (planeMon o A) = 0 at h1
  rw [planeN_apply, if_pos rfl] at h1
  exact one_ne_zero h1

theorem ex_one (F : WHat V K) : ex F 1 = F := by
  rw [ex, npow_succ, npow_zero, nprod_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]

/-- If the conjugation with `:e^F:` fixes a series `f` whose monomials all have the area `a`, and all monomials of `F` have the area `A > 0`, then `f` commutes with `F`: this is the part of area `a + A`. -/
theorem commute_of_conj {M₀ : Set (Mon O)} {F : WHat V K} (h : ExpData M₀ F) {A : ℝ} (hA : 0 < A) (hM : ∀ b ∈ M₀, b.A = A) {f : WHat V K} {a : ℝ} (hf : ∀ m, f.1 m ≠ 0 → m.A = a) (hc : conj (nexpUnit h) f = f) : f * F = F * f := by
  have h1 : f * nexp h = nexp h * f := by
    rw [← nexpUnit_val h]
    calc f * (nexpUnit h : WHat V K) = nexpUnit h * conj (nexpUnit h) f := by rw [conj_apply, mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [hc]
  have hj : ∀ j m, (ex F j).1 m ≠ 0 → m.A = j * A := fun j m hm => by
    obtain ⟨S, hS, hS'⟩ := h.join_ex hm
    rw [hS'.area, Multiset.map_congr rfl fun b hb => hM b (hS'.mem b hb), Multiset.map_const', Multiset.sum_replicate, hS, nsmul_eq_mul]
  have key : ∀ T : Op V K, Sums F h T → (∀ j n, (T (ex F j)).1 n ≠ 0 → n.A = a + j * A) → ∀ n, (T F).1 n = open Classical in if n.A = a + A then (T (nexp h)).1 n else 0 := fun T s ht n => by
    classical
    split_ifs with hn
    · rw [s.eq, csum_apply, finsum_eq_single _ 1 fun j hj1 => ?_, ex_one]
      by_contra h2
      have h3 := ht j n h2
      rw [hn, add_right_inj] at h3
      have h4 : ((1 : ℝ) - j) * A = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h4 | h4
      · exact hj1 (by exact_mod_cast (sub_eq_zero.1 h4).symm)
      · exact hA.ne' h4
    · by_contra h2
      rw [← ex_one F] at h2
      exact hn (by rw [ht 1 n h2, Nat.cast_one, one_mul])
  refine WHat.ext fun n => ?_
  have e1 := key (L f) (sums_L h f) (fun j n hn => by
    obtain ⟨m, m', g1, g2, g3⟩ := WHat.exists_of_mul_ne hn
    rw [g3.A, hf m g1, hj j m' g2]) n
  have e2 := key (R f) (sums_R h f) (fun j n hn => by
    obtain ⟨m, m', g1, g2, g3⟩ := WHat.exists_of_mul_ne hn
    rw [g3.A, hj j m g1, hf m' g2, add_comm]) n
  change (f * F).1 n = _ at e1
  change (F * f).1 n = _ at e2
  rw [e1, e2, L_apply, R_apply, h1]

/-- **The conditions `ExpData` hold for one even monomial** of positive area, which may contain odd letters. -/
theorem expData_mo {b : Mon O} (hr : b.IsReduced V) (h0 : V.mpar b = 0) (hh : -1 ≤ b.h) (hA : 0 < b.A) (hp : V.act b.q ≤ V.act b.p + K * b.A) : ExpData {b} (mo V K b) where
  elem :=
    { area_nonneg := by rintro _ rfl; exact hA.le
      period := by rintro _ rfl; exact hp
      nu_pos := by rintro _ rfl h; exact absurd h hA.ne'
      finite := fun _ => (Set.finite_singleton _).subset fun _ h => h.1 }
  supp _ hm := mo_ne hm
  even := by
    have h := (par_mo (V := V) (K := K) b).gr 1
    rw [h0, mul_zero, χ_zero, one_smul] at h
    exact h
  low := WHat.hGe_anti hh (mo_mem b)

theorem mo_ne_zero {b : Mon O} (hr : b.IsReduced V) : mo V K b ≠ 0 := fun h => by
  classical
  have h1 : (mo V K b).1 b = 0 := by rw [h]; rfl
  have h2 := (V.dataHat K).basis_apply hr b
  rw [if_pos rfl] at h2
  exact one_ne_zero (h2.symm.trans h1)

/-- The monomial `ħ⁻¹ T p_1 p_3` of a cylinder with two positive ends at odd letters. -/
def oddMon : Mon ℕ := ⟨0, Finsupp.single 1 1 + Finsupp.single 3 1, -1, 1⟩

theorem oddMon_isReduced : oddMon.IsReduced exampleVars := fun o _ => ⟨zero_le_one, by
  change Finsupp.single 1 1 o + Finsupp.single 3 1 o ≤ 1
  simp only [Finsupp.single_apply]
  split_ifs <;> omega⟩

/-- **The conditions `ExpData` hold for a series in odd letters**, `F = ħ⁻¹ T p_1 p_3`; it is not `0` by `mo_ne_zero`. -/
theorem expData_odd (K : ℝ≥0) : ExpData {oddMon} (mo exampleVars K oddMon) := by
  refine expData_mo oddMon_isReduced ?_ le_rfl one_pos ?_
  · have h3 : exampleVars.odd 3 := by change Odd 3; decide
    unfold Vars.mpar oddMon
    simp only [map_zero, zero_add, map_add]
    rw [Vars.par_single, Vars.par_single, if_pos odd_one, if_pos h3]
    simp only [tot, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
    decide
  · have h : exampleVars.act oddMon.q = 0 := by simp [oddMon, Vars.act]
    rw [h]
    exact add_nonneg (Vars.act_nonneg _ _) (mul_nonneg K.2 zero_le_one)

/-- The Hamiltonian `H₀ = ħ⁻¹ T q_0 p_1` over `ħ`. -/
def exampleHbar (K : ℝ≥0) : HbarHam (hbarPartWHat exampleVars K) where
  toHam := exampleHam K
  mem := WHat.ħ_mul_mem_iff.2 (toHat_mem_hGe.2 (mon_mem_hGe le_rfl))

/-- `H₁ = U⁻¹ H₀ U` for `U = :e^F:` with `F = ħ⁻¹ T p_0`. -/
def exampleHbar' (K : ℝ≥0) : HbarHam (hbarPartWHat exampleVars K) := conjHam (expData_plane not_odd_zero one_pos) (exampleHbar K)

/-- **`H₁ ≠ H₀`.** -/
theorem exampleHbar_ne : (exampleHbar' K).H ≠ (exampleHbar K).H := by
  classical
  intro h
  have h1 := commute_of_conj (K := K) (expData_plane not_odd_zero one_pos) one_pos (by rintro _ rfl; rfl) (f := (exampleHbar K).H) (a := 1) (fun m hm => by
    change (mon exampleVars cylMon).1 m ≠ 0 at hm
    rw [mon_apply] at hm
    rw [(ite_ne_right_iff.1 hm).1.1]; rfl) h
  refine exampleHam_ne (K := K) ?_
  change conj (planeUnit exampleVars K 0 one_pos) (exampleHam K).H = (exampleHam K).H
  have h2 : (exampleHam K).H * planeUnit exampleVars K 0 one_pos = planeUnit exampleVars K 0 one_pos * (exampleHam K).H := by
    rw [planeUnit_val, mul_add, add_mul, mul_one, one_mul]
    exact congrArg _ h1
  rw [conj_apply, mul_assoc, h2, Units.inv_mul_cancel_left]

/-- **All hypotheses of `hbarHomologyEquiv` hold with `F ≠ 0` and `H₁ ≠ H₀`.** -/
def exampleHbarIso (K : ℝ≥0) : (exampleHbar K).hbarHomology ≃ₐ[HbarT] (exampleHbar' K).hbarHomology :=
  hbarHomologyEquiv (expData_plane not_odd_zero one_pos) _ _ (conjHam_eq _ _)

end WHat

end SFT.Weyl

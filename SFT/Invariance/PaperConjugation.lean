import SFT.Invariance.HbarInvariance
import SFT.Invariance.PaperAlgebra

/-!
# The conjugation with `:e^F:` on the Weyl algebra of Eliashberg–Givental–Hofer

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4. The algebra `WP V pol` of `SFT/Invariance/PaperAlgebra.lean` has the supports of the source. This file carries identities of series from the completion `WHat V K` to it: the structure constants are the same, so only the supports have to be compared.

* `HbarHam.equivOfConj`: an even unit `U` with `H₀ U = U H₁` whose conjugation preserves `W₊` gives an isomorphism of the homology rings over `HbarT`; **`HbarHam.isoOverHbar_of_conj`**: it preserves the parity.
* `admP_of_admHat`: the supports in `WHat V K` which are admissible in `WP V pol`.
* `WHat.nexp_add`: `:e^{F+G}: = :e^F: · :e^G:` for the normally ordered product.
* `IsPeriodic V pol M₀`: `T(N) ≤ T(P)` for the monomials in `M₀`, and, if `pol` holds, `A = T(P) - T(N)`. For contact forms both hold.
* `HbarHam.toP`: a Hamiltonian over `ħ` of `WHat V K` whose support is admissible in `WP V pol`, as a Hamiltonian there; `HbarHam.toWP`: the same from `W V`.
* **`WP.isoOverHbar`**: for `U = :e^F:` with `H₀ U = U H₁` (`WHat.ExpRel`) the homologies of `[H₀, ·]` and `[H₁, ·]` on `W₊ = WPPos V pol` are isomorphic. The terms of `F` without letters `p` have no letters at all by `IsPeriodic`; they are central, and are split off first. For the other terms `h + |P| ≥ 0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

/-! ## 1. Conjugations which preserve `W₊` -/

section Conj

variable {A : Type*} [Ring A] [Algebra ℚ A] {π : Parity A} {𝔓 : HbarPart π} {h₀ h₁ : HbarHam 𝔓} {U : Aˣ}

/-- The conjugation on `W₊`. -/
def HbarPart.conjPos (𝔓 : HbarPart π) (hU : ∀ f, conj U f ∈ 𝔓.pos ↔ f ∈ 𝔓.pos) : 𝔓.pos ≃+* 𝔓.pos where
  toFun f := ⟨conj U f.1, (hU _).2 f.2⟩
  invFun f := ⟨(conj U).symm f.1, (hU _).1 (by rw [RingEquiv.apply_symm_apply]; exact f.2)⟩
  left_inv f := Subtype.ext ((conj U).symm_apply_apply f.1)
  right_inv f := Subtype.ext ((conj U).apply_symm_apply f.1)
  map_mul' f g := Subtype.ext (map_mul (conj U) f.1 g.1)
  map_add' f g := Subtype.ext (map_add (conj U) f.1 g.1)

theorem HbarHam.conjPos_D (hU : ∀ f, conj U f ∈ 𝔓.pos ↔ f ∈ 𝔓.pos) (i : Intertwines h₀.toHam h₁.toHam U) (f : 𝔓.pos) : 𝔓.conjPos hU (h₀.oddDer.D f) = h₁.oddDer.D (𝔓.conjPos hU f) :=
  Subtype.ext (i.conj_D f.1)

/-- **An even unit `U` with `H₀ U = U H₁` whose conjugation preserves `W₊`** gives an isomorphism of the homologies on `W₊`, linear over `ħ` and `T`. -/
def HbarHam.equivOfConj (hU : ∀ f, conj U f ∈ 𝔓.pos ↔ f ∈ 𝔓.pos) (i : Intertwines h₀.toHam h₁.toHam U) : h₀.hbarHomology ≃ₐ[HbarT] h₁.hbarHomology :=
  AlgEquiv.ofRingEquiv (f := (h₀.oddDer.homologyEquiv h₁.oddDer (𝔓.conjPos hU) (HbarHam.conjPos_D hU i) : h₀.hbarHomology ≃+* h₁.hbarHomology)) fun r =>
    OddDer.homologyEquiv_cls _ _ _ _ ⟨𝔓.scalar r, h₀.D_scalar r⟩ ⟨𝔓.scalar r, h₁.D_scalar r⟩ (Subtype.ext (by
      change ↑U⁻¹ * (𝔓.scalar r : A) * (U : A) = 𝔓.scalar r
      rw [mul_assoc, 𝔓.scalar_comm_val, Units.inv_mul_cancel_left]))

/-- **The isomorphism preserves the parity.** -/
theorem HbarHam.isoOverHbar_of_conj (hU : ∀ f, conj U f ∈ 𝔓.pos ↔ f ∈ 𝔓.pos) (i : Intertwines h₀.toHam h₁.toHam U) : h₀.IsoOverHbar h₁ :=
  ⟨equivOfConj hU i, OddDer.homologyEquiv_parity h₀.oddDer h₁.oddDer (𝔓.conjPos hU) (conjPos_D hU i) (fun f => Subtype.ext (i.conj_σ f.1).symm)⟩

end Conj

/-! ## 2. The passage from `WHat V K` to `WP V pol` -/

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {pol : Prop}

/-- Finite sets are admissible. -/
theorem ProductData.adm_of_finite {I : Type*} (D : ProductData I) {s : Set I} (hs : s.Finite) (h : s ⊆ D.red) : D.Adm s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact D.adm_empty
  | @insert a s _ _ ih => exact D.adm_mono (Set.insert_eq a s).subset (D.adm_union (D.adm_singleton (h (Set.mem_insert _ _))) (ih ((Set.subset_insert _ _).trans h)))

/-- **Comparison of the supports.** A support in `WHat V K` is admissible in `WP V pol` if `h + |P|` is bounded below, `T(N) ≤ T(P) + b`, and, for `pol`, `A ≤ T(P) + b`. -/
theorem admP_of_admHat {s : Set (Mon O)} (hs : V.AdmHat K s) {b : ℝ} {c : ℤ} (h1 : ∀ m ∈ s, c ≤ m.dg) (h2 : ∀ m ∈ s, V.act m.q ≤ V.act m.p + b) (h3 : pol → ∀ m ∈ s, m.A ≤ V.act m.p + b) : V.AdmP pol s := by
  have key : ∀ C A : ℝ, {m | m ∈ V.band s C ∧ m.A ≤ A}.Finite := fun C A => by
    obtain ⟨E, hE⟩ := ((V.finite_act_le (C + b)).image fun a => (a.degree : ℝ)).bddAbove
    obtain ⟨E', hE'⟩ := ((V.finite_act_le C).image fun a => (a.degree : ℝ)).bddAbove
    refine (hs.2.2 (max (max C A) (2 * C + E + E'))).subset ?_
    rintro m ⟨⟨hm, k1, k2⟩, k3⟩
    have a1 : (m.q.degree : ℝ) ≤ E := hE ⟨m.q, (h2 m hm).trans (by linarith), rfl⟩
    have a2 : (m.p.degree : ℝ) ≤ E' := hE' ⟨m.p, k1, rfl⟩
    refine ⟨hm, k1.trans ((le_max_left _ _).trans (le_max_left _ _)), k3.trans ((le_max_right _ _).trans (le_max_left _ _)), le_trans ?_ (le_max_right _ _)⟩
    have a3 : (m.nu : ℝ) = 2 * m.h + m.q.degree + m.p.degree := by unfold Mon.nu; push_cast; rfl
    rw [a3]; linarith
  refine ⟨hs.1, ⟨c, h1⟩, fun C => ⟨(V.finite_act_le (C + b)).subset ?_, key C, fun hp => (key C (C + b)).subset fun m hm => ⟨hm, (h3 hp m hm.1).trans (by linarith [hm.2.1])⟩⟩⟩
  rintro _ ⟨m, hm, rfl⟩
  exact (h2 m hm.1).trans (by linarith [hm.2.1])

/-- **A map `f ↦ u f v` which preserves the powers `ħ^h`, `h ≥ k`, in `WHat V K` does so in `WP V pol`**, if `u`, `v` lie in both algebras. Each coefficient of `u f v` depends on finitely many monomials of `f` only. -/
theorem WP.mul_mul_mem {u v : WP V pol} {u' v' : WHat V K} (hu : u.1 = u'.1) (hv : v.1 = v'.1) {k : ℤ} (h : ∀ f ∈ WHat.hGe V K k, u' * f * v' ∈ WHat.hGe V K k) {f : WP V pol} (hf : f ∈ WP.hGe V pol k) : u * f * v ∈ WP.hGe V pol k := by
  classical
  intro n hn
  by_contra hk
  apply hn
  let D := V.dataP pol
  -- the monomials of `f` which contribute
  let S : Set (Mon O) := {m | f.1 m ≠ 0 ∧ ∃ i j l, u.1 i ≠ 0 ∧ v.1 l ≠ 0 ∧ V.c i m j ≠ 0 ∧ V.c j l n ≠ 0}
  have hS : S.Finite := by
    refine ((D.pair_finite (D.adm_mul u.2 f.2) v.2 n).biUnion fun x _ => (D.pair_finite u.2 f.2 x.1).image Prod.snd).subset ?_
    rintro m ⟨h1, i, j, l, h2, h3, h4, h5⟩
    exact Set.mem_biUnion (x := (j, l)) ⟨⟨i, h2, m, h1, h4⟩, h3, h5⟩ ⟨(i, m), ⟨h2, h1, h4⟩, rfl⟩
  let g : Mon O → ℚ := fun m => if m ∈ S then f.1 m else 0
  have hg : support g ⊆ S := fun m hm => (ite_ne_right_iff.1 hm).1
  have hg' : support g ⊆ support f.1 := fun m hm => (hg hm).1
  let f₁ : WP V pol := ⟨g, D.adm_mono hg' f.2⟩
  let f₁' : WHat V K := ⟨g, (V.dataHat K).adm_of_finite (hS.subset hg) fun m hm => f.2.1 m (hg' hm)⟩
  have e1 : (u * (f - f₁) * v).1 n = 0 := by
    by_contra h0
    obtain ⟨j, l, h1, h2, h3⟩ := WP.exists_of_mul_ne h0
    obtain ⟨i, m, h4, h5, h6⟩ := WP.exists_of_mul_ne h1
    have h7 : f.1 m - g m ≠ 0 := h5
    have h8 : m ∉ S := fun hm => h7 (by rw [show g m = f.1 m from if_pos hm, sub_self])
    have h9 : f.1 m ≠ 0 := fun h => h7 (by rw [h, show g m = 0 from if_neg h8, sub_self])
    exact h8 ⟨h9, i, j, l, h4, h2, h6, h3⟩
  have e2 : (u * f₁ * v).1 = (u' * f₁' * v').1 := mul_val_congr D (V.dataHat K) rfl (mul_val_congr D (V.dataHat K) rfl hu rfl) hv
  have e3 : (u * f₁ * v).1 n = 0 := by
    by_contra h0
    rw [e2] at h0
    exact hk (h f₁' (fun m hm => hf m (hg' hm)) n h0)
  have e4 : u * f * v = u * (f - f₁) * v + u * f₁ * v := by rw [mul_sub, sub_mul, sub_add_cancel]
  rw [e4]
  change (u * (f - f₁) * v).1 n + (u * f₁ * v).1 n = 0
  rw [e1, e3, add_zero]

/-- A series of `WHat V K` whose support is admissible in `WP V pol`. -/
def WHat.toP (f : WHat V K) (h : V.AdmP pol (support f.1)) : WP V pol := ⟨f.1, h⟩

/-- **A Hamiltonian over `ħ` whose support is admissible in `WP V pol`, as a Hamiltonian there.** -/
def HbarHam.toP (h : HbarHam (hbarPartWHat V K)) (hs : V.AdmP pol (support h.H.1)) : HbarHam (hbarPartWP V pol) where
  H := WHat.toP h.H hs
  odd := Subtype.ext (congrArg (fun f : WHat V K => f.1) h.odd)
  sq := Subtype.ext ((mul_val_congr (V.dataP pol) (V.dataHat K) rfl rfl rfl).trans (congrArg (fun f : WHat V K => f.1) h.sq))
  mem := WP.ħ_mul_mem_iff.2 (WHat.ħ_mul_mem_iff.1 h.mem)

/-- **A Hamiltonian over `ħ` in `W V` whose support is admissible in `WP V pol`, as a Hamiltonian there.** No constant `K` occurs. -/
def HbarHam.toWP (h : HbarHam (hbarPartW V)) (hs : V.AdmP pol (support h.H.1)) : HbarHam (hbarPartWP V pol) where
  H := ⟨h.H.1, hs⟩
  odd := Subtype.ext (congrArg (fun f : W V => f.1) h.odd)
  sq := Subtype.ext ((mul_val_congr (V.dataP pol) V.data rfl rfl rfl).trans (congrArg (fun f : W V => f.1) h.sq))
  mem := WP.ħ_mul_mem_iff.2 (W.ħ_mul_mem_iff.1 h.mem)

theorem HbarHam.toHat_toP (h : HbarHam (hbarPartW V)) (hK : h.H ∈ hatSub V K) (hs : V.AdmP pol (support h.H.1)) : (h.toHat hK).toP hs = h.toWP hs := rfl

/-! ## 3. Sets of monomials which are closed under contractions -/

/-- A property of monomials which holds for `1` and passes to products with contractions. -/
structure IsClosedProp (P : Mon O → Prop) : Prop where
  zero : P 0
  contr : ∀ {m m' n}, P m → P m' → Contr m m' n → P n

namespace WHat

variable {P : Mon O → Prop}

/-- All monomials of `f` have the property `P`. -/
def Has (P : Mon O → Prop) (f : WHat V K) : Prop := ∀ m, f.1 m ≠ 0 → P m

theorem Has.one (hP : IsClosedProp P) : Has P (1 : WHat V K) := fun m hm => by
  classical
  rw [WHat.one_apply] at hm
  rw [(ite_ne_right_iff.1 hm).1]; exact hP.zero

theorem Has.mul (hP : IsClosedProp P) {f g : WHat V K} (hf : Has P f) (hg : Has P g) : Has P (f * g) := fun _ hn =>
  let ⟨_, _, h1, h2, h3⟩ := WHat.exists_of_mul_ne hn
  hP.contr (hf _ h1) (hg _ h2) h3

theorem Has.pow (hP : IsClosedProp P) {f : WHat V K} (hf : Has P f) (k : ℕ) : Has P (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one hP
  | succ k ih => rw [pow_succ]; exact ih.mul hP hf

theorem Has.sub {f g : WHat V K} (hf : Has P f) (hg : Has P g) : Has P (f - g) := fun m hm => by
  by_contra h
  apply hm
  change f.1 m - g.1 m = 0
  rw [not_not.1 (mt (hf m) h), not_not.1 (mt (hg m) h), sub_zero]

theorem Has.csum {ι : Type*} {f : ι → WHat V K} (h : LocFin (D := V.dataHat K) f) (hf : ∀ i, Has P (f i)) : Has P (Weyl.csum (D := V.dataHat K) f h) := fun m hm => by
  obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  exact hf i m hi

theorem Has.nexp (hP : IsClosedProp P) {M₀ : Set (Mon O)} {F : WHat V K} (h : ExpData M₀ F) (hF : Has P F) : Has P (nexp h) := by
  have h1 : ∀ k, Has P (npow F k) := fun k => by
    induction k with
    | zero => exact .one hP
    | succ k ih =>
      rw [npow_succ]
      intro n hn
      obtain ⟨m, m', h1, h2, -, h3⟩ := exists_of_nprod_ne hn
      exact hP.contr (hF m h1) (ih m' h2) h3
  exact .csum h.locFin fun k m hm => h1 k m (right_ne_zero_of_mul (a := ((k.factorial : ℚ)⁻¹)) hm)

theorem Has.nexp_inv (hP : IsClosedProp P) {M₀ : Set (Mon O)} {F : WHat V K} (h : ExpData M₀ F) (hF : Has P F) : Has P (↑(nexpUnit h)⁻¹ : WHat V K) := by
  have h1 : Has P (-(WHat.nexp h - 1)) := by rw [neg_sub]; exact (Has.one hP).sub (hF.nexp hP h)
  exact .csum (h.hasFactors.locFin h.elem) fun k => h1.pow hP k

/-! ## 4. The exponential of a sum -/

variable {M₀ : Set (Mon O)} {F G : WHat V K}

open Finset in
theorem ex_add (hF : Par 0 F) (k : ℕ) : ex (F + G) k = ∑ p ∈ antidiagonal k, nprod (ex F p.1) (ex G p.2) := by
  have hc : Commute (M F) (M G) := by
    change M F * M G = M G * M F
    rw [← M_nprod, ← M_nprod, hF.nprod_comm]
  have hM : M (F + G) = M F + M G := LinearMap.ext fun f => by
    apply (toNorm V K).injective
    change toNorm V K (nprod (F + G) f) = toNorm V K (nprod F f + nprod G f)
    rw [map_add, toNorm_nprod, toNorm_nprod, toNorm_nprod, map_add, add_mul]
  rw [ex, npow, hM, hc.add_pow', LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : ((k.factorial : ℚ)⁻¹) * (k.choose p.1 : ℚ) = (p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹ := by
    have h2 : ((p.1 + p.2).choose p.1 : ℚ) * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have a := Nat.cast_ne_zero (R := ℚ).2 p.1.factorial_ne_zero
    have b := Nat.cast_ne_zero (R := ℚ).2 p.2.factorial_ne_zero
    have c := Nat.cast_ne_zero (R := ℚ).2 (p.1 + p.2).factorial_ne_zero
    rw [← hp]
    field_simp
    rw [← h2]
  rw [← Nat.cast_smul_eq_nsmul ℚ, LinearMap.smul_apply, smul_smul, h1, ex, ex, nprod_smul, ← M_apply (((p.1.factorial : ℚ)⁻¹) • npow F p.1), M_smul, M_npow, LinearMap.smul_apply, smul_smul, mul_comm (p.2.factorial : ℚ)⁻¹]
  rfl

/-- **`:e^{F+G}:` is the normally ordered product of `:e^F:` and `:e^G:`.** -/
theorem nexp_add (h : ExpData M₀ F) (h' : ExpData M₀ G) (h'' : ExpData M₀ (F + G)) : nexp h'' = nprod (nexp h) (nexp h') := WHat.ext fun n => by
  have h1 := LocFin.toNorm h.locFin
  have h2 := LocFin.toNorm h'.locFin
  have h3 : (nprod (nexp h) (nexp h')).1 n = ∑ᶠ p : ℕ × ℕ, (nprod (ex F p.1) (ex G p.2)).1 n := csum_mul_csum_apply h1 h2 n
  refine (nexp_apply h'' n).trans (Eq.trans ?_ (h3.trans (finsum_antidiagonal (mul_pairs_finite h1 h2 n))).symm)
  exact finsum_congr fun k => by rw [ex_add h.par, coeff_sum (D := V.dataHat K)]

end WHat

/-! ## 5. The isomorphism -/

variable (V pol) in
/-- **The conditions on the periods**: `T(N) ≤ T(P)`; and `A = T(P) - T(N)`, if the coefficients have to be Laurent polynomials. -/
structure IsPeriodic (M₀ : Set (Mon O)) : Prop where
  period : ∀ m ∈ M₀, V.act m.q ≤ V.act m.p
  area : pol → ∀ m ∈ M₀, m.A = V.act m.p - V.act m.q

variable (V pol) in
/-- The property of the monomials of `:e^F:`. -/
def PeriodicMon (m : Mon O) : Prop := 0 ≤ m.dg ∧ V.act m.q ≤ V.act m.p ∧ (pol → m.A = V.act m.p - V.act m.q)

theorem isClosedProp_periodicMon : IsClosedProp (PeriodicMon V pol) where
  zero := ⟨le_rfl, le_rfl, fun _ => (sub_self _).symm⟩
  contr := fun {m m' n} h h' hc => by
    obtain ⟨z, -, z1, z2, -, -⟩ := hc.act (V := V)
    refine ⟨by rw [hc.dg]; exact add_nonneg h.1 h'.1, by linarith [h.2.1, h'.2.1], fun hp => ?_⟩
    rw [hc.A, h.2.2 hp, h'.2.2 hp]; linarith

/-- A series of `WHat V K` whose monomials have the property lies in `WP V pol`. -/
theorem WHat.Has.admP {f : WHat V K} (h : WHat.Has (PeriodicMon V pol) f) : V.AdmP pol (support f.1) :=
  admP_of_admHat f.2 (b := 0) (c := 0) (fun m hm => (h m hm).1) (fun m hm => by rw [add_zero]; exact (h m hm).2.1) fun hp m hm => by
    rw [(h m hm).2.2 hp]; linarith [V.act_nonneg m.q]

/-- A series in `ħ⁻¹ W₊` with the conditions on the periods lies in `WP V pol`. -/
theorem IsPeriodic.admP {M₀ : Set (Mon O)} (h : IsPeriodic V pol M₀) {f : WHat V K} (hf : f ∈ WHat.hGe V K (-1)) (hs : ∀ m, f.1 m ≠ 0 → m ∈ M₀) : V.AdmP pol (support f.1) :=
  admP_of_admHat f.2 (b := 0) (c := -1) (fun m hm => by
      have := hf m hm
      have : (0 : ℤ) ≤ m.p.degree := Int.natCast_nonneg _
      unfold Mon.dg; omega) (fun m hm => by rw [add_zero]; exact h.period m (hs m hm)) fun hp m hm => by
    rw [h.area hp m (hs m hm)]; linarith [V.act_nonneg m.q]

theorem Vars.act_pos {a : O →₀ ℕ} (h : a ≠ 0) : 0 < V.act a := by
  obtain ⟨o, ho⟩ := Finsupp.ne_iff.1 h
  exact Finset.sum_pos' (fun o _ => mul_nonneg (Nat.cast_nonneg _) (V.T_pos o).le) ⟨o, Finsupp.mem_support_iff.2 ho, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero ho)) (V.T_pos o)⟩

namespace WHat

variable {M₀ : Set (Mon O)} {F : WHat V K}

open Classical in
/-- The part of a series with the property `P`. -/
def part (P : Mon O → Prop) (F : WHat V K) : WHat V K := ⟨fun m => if P m then F.1 m else 0, (V.dataHat K).adm_mono (fun _ hm => (ite_ne_right_iff.1 hm).2) F.2⟩

theorem part_ne {P : Mon O → Prop} {m : Mon O} (h : (part P F).1 m ≠ 0) : P m ∧ F.1 m ≠ 0 := by
  classical exact ite_ne_right_iff.1 h

theorem part_add (P : Mon O → Prop) : part P F + part (fun m => ¬ P m) F = F := WHat.ext fun m => by
  change (part P F).1 m + (part (fun m => ¬ P m) F).1 m = F.1 m
  by_cases h : P m
  · rw [show (part P F).1 m = F.1 m from if_pos h, show (part (fun m => ¬ P m) F).1 m = 0 from if_neg (not_not.2 h), add_zero]
  · rw [show (part P F).1 m = 0 from if_neg h, show (part (fun m => ¬ P m) F).1 m = F.1 m from if_pos h, zero_add]

theorem ExpData.part (h : ExpData M₀ F) (P : Mon O → Prop) : ExpData M₀ (WHat.part P F) where
  elem := h.elem
  supp m hm := h.supp m (part_ne hm).2
  even := WHat.ext fun m => by
    classical
    have h1 : χ (V.mpar m) * F.1 m = F.1 m := congrArg (fun f : WHat V K => f.1 m) h.even
    change χ (V.mpar m) * (if P m then F.1 m else 0) = if P m then F.1 m else 0
    split_ifs
    · exact h1
    · exact mul_zero _
  low m hm := h.low m (part_ne hm).2

/-- **The terms of `F` without letters `p` can be left out**: `H₀ U = U H₁` holds for `U = :e^{F'}:`, where `F'` consists of the terms with letters `p`. The other terms have no letters at all, so they are central. -/
theorem intertwines_part (h : ExpData M₀ F) (hp : ∀ m ∈ M₀, m.p = 0 → m.q = 0) {H₀ H₁ : WHat V K} (e : H₀ * nexp h = nexp h * H₁) :
    H₀ * nexp (h.part fun m => m.p ≠ 0) = nexp (h.part fun m => m.p ≠ 0) * H₁ := by
  have hP : IsClosedProp fun m : Mon O => m.p = 0 ∧ m.q = 0 := ⟨⟨rfl, rfl⟩, fun {m m' n} h h' hc => by
    obtain ⟨Z, e1, e2, -⟩ := hc
    rw [h.1, h'.1, add_zero] at e2
    rw [h.2, h'.2, add_zero] at e1
    exact ⟨(add_eq_zero.1 e2).1, (add_eq_zero.1 e1).1⟩⟩
  have hG := h.part fun m => ¬ m.p ≠ 0
  have hF' := h.part fun m => m.p ≠ 0
  have h1 : Has (fun m => m.p = 0 ∧ m.q = 0) (nexp hG) := Has.nexp hP hG fun m hm => by
    have h2 := part_ne hm
    exact ⟨not_not.1 h2.1, hp m (h.supp m h2.2) (not_not.1 h2.1)⟩
  -- the central factor
  have c1 : ∀ f : WHat V K, nexp hG * f = nprod (nexp hG) f := fun f => mul_eq_nprod (Or.inl fun m hm => (h1 m hm).1)
  have c2 : ∀ f : WHat V K, f * nexp hG = nprod f (nexp hG) := fun f => mul_eq_nprod (Or.inr fun m hm => (h1 m hm).2)
  have c : ∀ f : WHat V K, nexp hG * f = f * nexp hG := fun f => by rw [c1, c2, hG.par_nexp.nprod_comm]
  have e1 : nexp h = nexp hG * nexp hF' := by
    rw [c, c2]
    have h2 : ExpData M₀ (part (fun m => m.p ≠ 0) F + part (fun m => ¬ m.p ≠ 0) F) := by rw [part_add]; exact h
    rw [← nexp_add hF' hG h2]
    congr 1
    exact (part_add _).symm
  rw [e1, ← mul_assoc, ← c, mul_assoc, mul_assoc] at e
  have e2 := congrArg (fun f => (↑(nexpUnit hG)⁻¹ : WHat V K) * f) e
  simpa only [← nexpUnit_val hG, Units.inv_mul_cancel_left] using e2

end WHat

namespace WP

variable {M₀ : Set (Mon O)} {h₀ h₁ : HbarHam (hbarPartWHat V K)}

/-- **The invariance of the homology on the Weyl algebra of the source.** Let `H₀` and `H₁` be related by one exponential, `H₀ U = U H₁` with `U = :e^F:` (`WHat.ExpRel`), and let the monomials in `M₀` satisfy the conditions `IsPeriodic` on the periods. Then `H₀`, `H₁` lie in `WP V pol`, and the homology rings of `[H₀, ·]` and `[H₁, ·]` on `W₊ = WPPos V pol` are isomorphic over `HbarT`, by an isomorphism which preserves the parity. -/
theorem isoOverHbar (hp : IsPeriodic V pol M₀) (r : WHat.ExpRel M₀ h₀ h₁) :
    (h₀.toP (hp.admP (WHat.ħ_mul_mem_iff.1 h₀.mem) r.supp₀)).IsoOverHbar (h₁.toP (hp.admP (WHat.ħ_mul_mem_iff.1 h₁.mem) r.supp₁)) := by
  obtain ⟨F, h, e⟩ := r.exists_exp
  have k₀ := hp.admP (WHat.ħ_mul_mem_iff.1 h₀.mem) r.supp₀
  have k₁ := hp.admP (WHat.ħ_mul_mem_iff.1 h₁.mem) r.supp₁
  have hq : ∀ m ∈ M₀, m.p = 0 → m.q = 0 := fun m hm h0 => by
    by_contra h1
    have h2 := hp.period m hm
    rw [h0, show V.act 0 = 0 from Finsupp.sum_zero_index] at h2
    exact absurd h2 (not_le.2 (Vars.act_pos h1))
  have hF := h.part fun m => m.p ≠ 0
  have e' := WHat.intertwines_part h hq e
  have i := WHat.intertwines_nexp hF e'
  have hF' : WHat.Has (PeriodicMon V pol) (WHat.part (fun m => m.p ≠ 0) F) := fun m hm => by
    have h1 := WHat.part_ne hm
    have h2 := h.low m h1.2
    have h3 : 0 < m.p.degree := Nat.pos_of_ne_zero fun h => h1.1 ((Finsupp.degree_eq_zero_iff _).1 h)
    exact ⟨by unfold Mon.dg; omega, hp.period m (h.supp m h1.2), fun k => hp.area k m (h.supp m h1.2)⟩
  have s1 : V.AdmP pol (support (WHat.nexpUnit hF : WHat V K).1) := by rw [WHat.nexpUnit_val]; exact (hF'.nexp isClosedProp_periodicMon hF).admP
  have s2 := (hF'.nexp_inv isClosedProp_periodicMon hF).admP
  have m1 : ∀ {f g f' : WHat V K} (a : V.AdmP pol (support f.1)) (b : V.AdmP pol (support g.1)) (c : V.AdmP pol (support f'.1)), f * g = f' → WHat.toP f a * WHat.toP g b = WHat.toP f' c := fun a b c h =>
    Subtype.ext ((mul_val_congr (V.dataP pol) (V.dataHat K) rfl rfl rfl).trans (congrArg (fun f : WHat V K => f.1) h))
  have o1 : V.AdmP pol (support (1 : WHat V K).1) := (WHat.Has.one isClosedProp_periodicMon).admP
  have o2 : WHat.toP (1 : WHat V K) o1 = (1 : WP V pol) := WP.hT_zero ▸ (Subtype.ext (WP.hT_val (K := K) 0 0)).symm
  let U : (WP V pol)ˣ := ⟨WHat.toP _ s1, WHat.toP _ s2, (m1 _ _ o1 (WHat.nexpUnit hF).mul_inv).trans o2, (m1 _ _ o1 (WHat.nexpUnit hF).inv_mul).trans o2⟩
  have hU : ∀ f, conj U f ∈ (hbarPartWP V pol).pos ↔ f ∈ (hbarPartWP V pol).pos := fun f => by
    refine ⟨fun hf => ?_, fun hf => WP.mul_mul_mem (u' := ↑(WHat.nexpUnit hF)⁻¹) (v' := WHat.nexpUnit hF) rfl rfl (fun g hg => (WHat.conj_nexpUnit_mem_hGe_iff hF).2 hg) hf⟩
    have h1 : (U : WP V pol) * conj U f * ↑U⁻¹ = f := by rw [conj_apply]; simp [mul_assoc]
    rw [← h1]
    refine WP.mul_mul_mem (u' := WHat.nexpUnit hF) (v' := ↑(WHat.nexpUnit hF)⁻¹) rfl rfl (fun g hg => (WHat.conj_nexpUnit_mem_hGe_iff hF).1 ?_) hf
    rw [conj_apply]; simpa [mul_assoc] using hg
  have hI : Intertwines (h₀.toP k₀).toHam (h₁.toP k₁).toHam U :=
    ⟨Subtype.ext (congrArg (fun f : WHat V K => f.1) i.even), Subtype.ext ((mul_val_congr (V.dataP pol) (V.dataHat K) rfl rfl rfl).trans ((congrArg (fun f : WHat V K => f.1) i.eq).trans (mul_val_congr (V.dataP pol) (V.dataHat K) rfl rfl rfl).symm))⟩
  exact HbarHam.isoOverHbar_of_conj hU hI

end WP

end SFT.Weyl

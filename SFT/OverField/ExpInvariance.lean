import SFT.OverField.Coefficients
import SFT.OverField.NormalConjugation

/-!
# The invariance over `ħ^g`, `g ≥ 0`, with the variables of closed forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5. The curves in a cobordism give `H₀ U = U H₁` with `U = :e^F:`, where `F` counts the connected curves and `H₀`, `H₁` belong to the two ends. If marked points are used, all series contain the variables `t_i` of closed forms, and their coefficients lie in a field `𝕜` of characteristic `0`, for example `ℝ`. Here the variables `t_i` are letters `p_o`, `o ∈ s`, whose partners `q_o` do not occur.

* **`HatOver.ExpRel s M₀ h₀ h₁`**: the relation `H₀ U = U H₁` with `U = :e^F:` and `F ∈ ħ⁻¹ W₊`. **`HatOver.ExpRel.isoOverCoeff`**: then the homologies of `[H₀, ·]` and `[H₁, ·]` on `W₊`, the series with the powers `ħ^g`, `g ≥ 0`, are isomorphic as algebras over the series in `t_i`, `ħ` and `T`.
* `WPOver`: the algebra with the supports of the source, with coefficients in `𝕜`; **`mem_posOver_WP_iff`**: its part `W₊` for `pol = True` is the algebra of the source.
* `HasPeriods V pol M₀`: `T(N) ≤ T(P)` for the monomials in `M₀`, and, if `pol` holds, `A + T(N) ≤ T(P)`. The variables `t_i` are among the letters `p`, so they enlarge `T(P)`; without them the equality `A = T(P) - T(N)` holds for contact forms.
* **`WPOver.isoOverCoeff`**: the invariance of the homology on the algebra of the source.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {pol : Prop} {s : Set O}

/-! ## 1. The invariance on the second completion -/

namespace HatOver

variable {M₀ : Set (Mon O)} {F : V.HatOver K 𝕜} {h₀ h₁ : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K))}

theorem nexpUnit_even (h : ExpData M₀ F) : (oParity 𝕜 (isWeyl_dataHat V K)).σ (nexpUnit h) = nexpUnit h := by
  rw [nexpUnit_val]
  refine HatOver.ext fun m => ?_
  change chi 𝕜 (V.mpar m) * (nexp h).1 m = (nexp h).1 m
  by_cases h0 : (nexp h).1 m = 0
  · rw [h0, mul_zero]
  · rw [h.par_nexp m h0, chi_zero, one_mul]

theorem intertwines_nexp (h : ExpData M₀ F) (e : h₀.H * nexp h = nexp h * h₁.H) : Intertwines h₀.toHam h₁.toHam (nexpUnit h) :=
  ⟨nexpUnit_even h, by rw [nexpUnit_val]; exact e⟩

/-- **Two Hamiltonians which are related by one exponential**: the monomials of `H₀` and `H₁` lie in `M₀`, and there is a series `F` with the conditions `ExpData M₀ F`, in particular `F ∈ ħ⁻¹ W₊`, in which the letters `q_o`, `o ∈ s`, do not occur, such that `H₀ U = U H₁` for `U = :e^F:`. -/
structure ExpRel (M₀ : Set (Mon O)) (h₀ h₁ : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K))) : Prop where
  supp₀ : ∀ m, h₀.H.1 m ≠ 0 → m ∈ M₀
  supp₁ : ∀ m, h₁.H.1 m ≠ 0 → m ∈ M₀
  exists_exp : ∃ (F : V.HatOver K 𝕜) (h : ExpData M₀ F), HasNoQ s F ∧ h₀.H * nexp h = nexp h * h₁.H

/-- **The invariance over the powers `ħ^g`, `g ≥ 0`, with the variables of closed forms.** -/
theorem ExpRel.isoOverCoeff (r : ExpRel M₀ h₀ h₁) : h₀.IsoOverCoeff h₁ := by
  obtain ⟨F, h, hs, e⟩ := r.exists_exp
  exact HbarHam.isoOverCoeff_of_conj (fun f => conj_nexpUnit_mem_posOver_iff h hs) (by rw [nexpUnit_val]; exact hasNoQ_nexp h hs) (intertwines_nexp h e)

/-- The Hamiltonian `U⁻¹ H U` for `U = :e^F:`. -/
def conjHam (h : ExpData M₀ F) (hs : HasNoQ s F) (h₀ : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K))) : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K)) where
  toHam := h₀.toHam.conj (nexpUnit h) (nexpUnit_even h)
  mem := (oħ_mul_mem_iff (isWeyl_dataHat V K)).2 ⟨(conj_nexpUnit_mem_oGe_iff h).2 h₀.H_mem_oGe,
    ((hasNoQ_nexpUnit_inv h hs).mul (isWeyl_dataHat V K) h₀.hasNoQ_H).mul (isWeyl_dataHat V K) (by rw [nexpUnit_val]; exact hasNoQ_nexp h hs)⟩

theorem conjHam_eq (h : ExpData M₀ F) (hs : HasNoQ s F) (h₀ : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K))) : h₀.H * nexp h = nexp h * (conjHam h hs h₀).H := by
  rw [← nexpUnit_val h]; exact (h₀.toHam.intertwines_conj (nexpUnit h) (nexpUnit_even h)).eq

end HatOver

/-! ## 2. The algebra of the source -/

variable (V pol 𝕜) in
/-- **The Weyl algebra with the supports of the source and coefficients in `𝕜`**, and with the series `:e^F:`. -/
abbrev WPOver : Submodule 𝕜 (Mon O → 𝕜) := (V.dataP pol).over 𝕜

/-- **The algebra of the source.** A function on the monomials is an element of `W₊` for `pol = True` if and only if its monomials are reduced, contain only the powers `ħ^g`, `g ≥ 0`, and no letter `q_o`, `o ∈ s`, and for each product `p^P` and each `g` only finitely many monomials `q^N p^P ħ^g T^A` occur. The product `p^P` contains the variables `t_i`. -/
theorem mem_posOver_WP_iff (f : Mon O → 𝕜) : (∃ F ∈ posOver 𝕜 s (isWeyl_dataP V True), F.1 = f) ↔
    (∀ m, f m ≠ 0 → m.IsReduced V ∧ 0 ≤ m.h ∧ ∀ o ∈ s, m.q o = 0) ∧ ∀ (P : O →₀ ℕ) (g : ℤ), {m | f m ≠ 0 ∧ m.p = P ∧ m.h = g}.Finite := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨fun m hm => ⟨F.2.1 m hm, hF.1 m hm, hF.2 m hm⟩, fun P g => ((F.2.2.2 (max (V.act P) g)).2.2 trivial).subset ?_⟩
    rintro m ⟨h1, rfl, rfl⟩
    exact ⟨h1, le_max_left _ _, le_max_right _ _⟩
  · rintro ⟨h1, h2⟩
    have h3 : ∀ C, (V.band (support f) C).Finite := fun C => by
      refine (((V.finite_act_le C).prod (Set.finite_Icc 0 ⌊C⌋)).biUnion fun x _ => h2 x.1 x.2).subset fun m hm => ?_
      exact Set.mem_biUnion (x := (m.p, m.h)) ⟨hm.2.1, (h1 m hm.1).2.1, Int.le_floor.2 hm.2.2⟩ ⟨hm.1, rfl, rfl⟩
    refine ⟨⟨f, fun m hm => (h1 m hm).1, ⟨0, fun m hm => ?_⟩, fun C => ⟨(h3 C).image _, fun A => (h3 C).subset fun _ hm => hm.1, fun _ => h3 C⟩⟩, ⟨fun m hm => (h1 m hm).2.1, fun m hm => (h1 m hm).2.2⟩, rfl⟩
    exact add_nonneg (h1 m hm).2.1 (Int.natCast_nonneg _)

/-- **A map `f ↦ u f v` which preserves the powers `ħ^h`, `h ≥ k`, in `V.HatOver K 𝕜` does so in `WPOver V 𝕜 pol`**, if `u`, `v` lie in both algebras. Each coefficient of `u f v` depends on finitely many monomials of `f` only. -/
theorem WPOver.mul_mul_mem {u v : WPOver V 𝕜 pol} {u' v' : V.HatOver K 𝕜} (hu : u.1 = u'.1) (hv : v.1 = v'.1) {k : ℤ} (h : ∀ f ∈ oGe 𝕜 (V.dataHat K) k, u' * f * v' ∈ oGe 𝕜 (V.dataHat K) k) {f : WPOver V 𝕜 pol} (hf : f ∈ oGe 𝕜 (V.dataP pol) k) : u * f * v ∈ oGe 𝕜 (V.dataP pol) k := by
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
  let g : Mon O → 𝕜 := fun m => if m ∈ S then f.1 m else 0
  have hg : support g ⊆ S := fun m hm => (ite_ne_right_iff.1 hm).1
  have hg' : support g ⊆ support f.1 := fun m hm => (hg hm).1
  let f₁ : WPOver V 𝕜 pol := ⟨g, D.adm_mono hg' f.2⟩
  let f₁' : V.HatOver K 𝕜 := ⟨g, (V.dataHat K).adm_of_finite (hS.subset hg) fun m hm => f.2.1 m (hg' hm)⟩
  have e1 : (u * (f - f₁) * v).1 n = 0 := by
    by_contra h0
    obtain ⟨j, l, h1, h2, h3⟩ := over_exists_of_mul_ne (isWeyl_dataP V pol) h0
    obtain ⟨i, m, h4, h5, h6⟩ := over_exists_of_mul_ne (isWeyl_dataP V pol) h1
    have h7 : f.1 m - g m ≠ 0 := h5
    have h8 : m ∉ S := fun hm => h7 (by rw [show g m = f.1 m from if_pos hm, sub_self])
    have h9 : f.1 m ≠ 0 := fun h => h7 (by rw [h, show g m = 0 from if_neg h8, sub_self])
    exact h8 ⟨h9, i, j, l, h4, h2, h6, h3⟩
  have e2 : (u * f₁ * v).1 = (u' * f₁' * v').1 := over_mul_val_congr (D := D) (D' := V.dataHat K) rfl (over_mul_val_congr (D := D) (D' := V.dataHat K) rfl hu rfl) hv
  have e3 : (u * f₁ * v).1 n = 0 := by
    by_contra h0
    rw [e2] at h0
    exact hk (h f₁' (fun m hm => hf m (hg' hm)) n h0)
  have e4 : u * f * v = u * (f - f₁) * v + u * f₁ * v := by rw [mul_sub, sub_mul, sub_add_cancel]
  rw [e4]
  change (u * (f - f₁) * v).1 n + (u * f₁ * v).1 n = 0
  rw [e1, e3, add_zero]

/-- A series of the second completion whose support is admissible in `WPOver V 𝕜 pol`. -/
def HatOver.toP (f : V.HatOver K 𝕜) (h : V.AdmP pol (support f.1)) : WPOver V 𝕜 pol := ⟨f.1, h⟩

/-- **A Hamiltonian over `ħ` whose support is admissible in the algebra of the source, as a Hamiltonian there.** -/
def HbarHam.toPOver (h : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K))) (hs : V.AdmP pol (support h.H.1)) : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataP V pol)) where
  H := HatOver.toP h.H hs
  odd := Subtype.ext (congrArg (fun f : V.HatOver K 𝕜 => f.1) h.odd)
  sq := Subtype.ext ((over_mul_val_congr (D := V.dataP pol) (D' := V.dataHat K) rfl rfl rfl).trans (congrArg (fun f : V.HatOver K 𝕜 => f.1) h.sq))
  mem := (oħ_mul_mem_iff (isWeyl_dataP V pol)).2 ⟨h.H_mem_oGe, h.hasNoQ_H⟩

/-! ## 3. Series with closed properties -/

namespace HatOver

variable {P : Mon O → Prop}

/-- All monomials of `f` have the property `P`. -/
def Has (P : Mon O → Prop) (f : V.HatOver K 𝕜) : Prop := ∀ m, f.1 m ≠ 0 → P m

theorem Has.one (hP : IsClosedProp P) : Has P (1 : V.HatOver K 𝕜) := fun m hm => by
  classical
  rw [HatOver.one_apply] at hm
  rw [(ite_ne_right_iff.1 hm).1]; exact hP.zero

theorem Has.mul (hP : IsClosedProp P) {f g : V.HatOver K 𝕜} (hf : Has P f) (hg : Has P g) : Has P (f * g) := fun _ hn =>
  let ⟨_, _, h1, h2, h3⟩ := HatOver.exists_of_mul_ne hn
  hP.contr (hf _ h1) (hg _ h2) h3

theorem Has.pow (hP : IsClosedProp P) {f : V.HatOver K 𝕜} (hf : Has P f) (k : ℕ) : Has P (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one hP
  | succ k ih => rw [pow_succ]; exact ih.mul hP hf

theorem Has.sub {f g : V.HatOver K 𝕜} (hf : Has P f) (hg : Has P g) : Has P (f - g) := fun m hm => by
  by_contra h
  apply hm
  change f.1 m - g.1 m = 0
  rw [not_not.1 (mt (hf m) h), not_not.1 (mt (hg m) h), sub_zero]

theorem Has.osum {ι : Type*} {f : ι → V.HatOver K 𝕜} (h : LocFinOver (D := V.dataHat K) f) (hf : ∀ i, Has P (f i)) : Has P (Weyl.osum (D := V.dataHat K) f h) := fun m hm => by
  obtain ⟨i, hi⟩ := not_forall.1 fun h' => hm (finsum_eq_zero_of_forall_eq_zero h')
  exact hf i m hi

theorem Has.nexp (hP : IsClosedProp P) {M₀ : Set (Mon O)} {F : V.HatOver K 𝕜} (h : ExpData M₀ F) (hF : Has P F) : Has P (nexp h) := by
  have h1 : ∀ k, Has P (npow F k) := fun k => by
    induction k with
    | zero => exact .one hP
    | succ k ih =>
      rw [npow_succ]
      intro n hn
      obtain ⟨m, m', h1, h2, -, h3⟩ := exists_of_nprod_ne hn
      exact hP.contr (hF m h1) (ih m' h2) h3
  exact .osum h.locFin fun k m hm => h1 k m (right_ne_zero_of_mul (a := ((k.factorial : 𝕜)⁻¹)) hm)

theorem Has.nexp_inv (hP : IsClosedProp P) {M₀ : Set (Mon O)} {F : V.HatOver K 𝕜} (h : ExpData M₀ F) (hF : Has P F) : Has P (↑(nexpUnit h)⁻¹ : V.HatOver K 𝕜) := by
  have h1 : Has P (-(HatOver.nexp h - 1)) := by rw [neg_sub]; exact (Has.one hP).sub (hF.nexp hP h)
  exact .osum (h.hasFactors.locFin h.elem) fun k => h1.pow hP k

/-! ## 4. The exponential of a sum -/

variable {M₀ : Set (Mon O)} {F G : V.HatOver K 𝕜}

open Finset in
theorem ex_add (hF : Par 0 F) (k : ℕ) : ex (F + G) k = ∑ p ∈ antidiagonal k, nprod (ex F p.1) (ex G p.2) := by
  have hc : Commute (M F) (M G) := by
    change M F * M G = M G * M F
    rw [← M_nprod, ← M_nprod, hF.nprod_comm]
  have hM : M (F + G) = M F + M G := LinearMap.ext fun f => by
    apply (toNormOver V K 𝕜).injective
    change toNormOver V K 𝕜 (nprod (F + G) f) = toNormOver V K 𝕜 (nprod F f + nprod G f)
    rw [map_add, toNorm_nprod, toNorm_nprod, toNorm_nprod, map_add, add_mul]
  rw [ex, npow, hM, hc.add_pow', LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : ((k.factorial : 𝕜)⁻¹) * (k.choose p.1 : 𝕜) = (p.1.factorial : 𝕜)⁻¹ * (p.2.factorial : 𝕜)⁻¹ := by
    have h2 : ((p.1 + p.2).choose p.1 : 𝕜) * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have a := Nat.cast_ne_zero (R := 𝕜).2 p.1.factorial_ne_zero
    have b := Nat.cast_ne_zero (R := 𝕜).2 p.2.factorial_ne_zero
    have c := Nat.cast_ne_zero (R := 𝕜).2 (p.1 + p.2).factorial_ne_zero
    rw [← hp]
    field_simp
    rw [← h2]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, LinearMap.smul_apply, smul_smul, h1, ex, ex, nprod_smul, ← M_apply (((p.1.factorial : 𝕜)⁻¹) • npow F p.1), M_smul, M_npow, LinearMap.smul_apply, smul_smul, mul_comm (p.2.factorial : 𝕜)⁻¹]
  rfl

/-- **`:e^{F+G}:` is the normally ordered product of `:e^F:` and `:e^G:`.** -/
theorem nexp_add (h : ExpData M₀ F) (h' : ExpData M₀ G) (h'' : ExpData M₀ (F + G)) : nexp h'' = nprod (nexp h) (nexp h') := HatOver.ext fun n => by
  have h1 := h.locFin.toNorm
  have h2 := h'.locFin.toNorm
  have h3 : (nprod (nexp h) (nexp h')).1 n = ∑ᶠ p : ℕ × ℕ, (nprod (ex F p.1) (ex G p.2)).1 n := osum_mul_osum_apply h1 h2 n
  refine (nexp_apply h'' n).trans (Eq.trans ?_ (h3.trans (finsum_antidiagonal (h1.pairs_finite h2 n))).symm)
  exact finsum_congr fun k => by rw [ex_add h.par, coeff_sum_over (D := V.dataHat K)]

end HatOver

/-! ## 5. The conditions on the periods -/

variable (V pol) in
/-- **The conditions on the periods**: `T(N) ≤ T(P)`; and `A + T(N) ≤ T(P)`, if the coefficients have to be Laurent polynomials in `T`. The letters `p` contain the variables of the closed forms. For contact forms `A = T(P') - T(N)`, where `P'` consists of the periodic orbits only, so both conditions hold. -/
structure HasPeriods (M₀ : Set (Mon O)) : Prop where
  period : ∀ m ∈ M₀, V.act m.q ≤ V.act m.p
  area : pol → ∀ m ∈ M₀, m.A + V.act m.q ≤ V.act m.p

theorem IsPeriodic.hasPeriods {M₀ : Set (Mon O)} (h : IsPeriodic V pol M₀) : HasPeriods V pol M₀ := ⟨h.period, fun hp m hm => by rw [h.area hp m hm, sub_add_cancel]⟩

variable (V pol) in
/-- The property of the monomials of `:e^F:`. -/
def PeriodMon (m : Mon O) : Prop := 0 ≤ m.dg ∧ V.act m.q ≤ V.act m.p ∧ (pol → m.A + V.act m.q ≤ V.act m.p)

theorem isClosedProp_periodMon : IsClosedProp (PeriodMon V pol) where
  zero := ⟨le_rfl, le_rfl, fun _ => (zero_add (V.act 0)).le⟩
  contr := fun {m m' n} h h' hc => by
    obtain ⟨z, -, z1, z2, -, -⟩ := hc.act (V := V)
    refine ⟨by rw [hc.dg]; exact add_nonneg h.1 h'.1, by linarith [h.2.1, h'.2.1], fun hp => ?_⟩
    have := hc.A
    linarith [h.2.2 hp, h'.2.2 hp]

/-- A series of the second completion whose monomials have the property lies in the algebra of the source. -/
theorem HatOver.Has.admP {f : V.HatOver K 𝕜} (h : HatOver.Has (PeriodMon V pol) f) : V.AdmP pol (support f.1) :=
  admP_of_admHat f.2 (b := 0) (c := 0) (fun m hm => (h m hm).1) (fun m hm => by rw [add_zero]; exact (h m hm).2.1) fun hp m hm => by
    linarith [(h m hm).2.2 hp, V.act_nonneg m.q]

/-- A series in `ħ⁻¹ W₊` with the conditions on the periods lies in the algebra of the source. -/
theorem HasPeriods.admP {M₀ : Set (Mon O)} (h : HasPeriods V pol M₀) {f : V.HatOver K 𝕜} (hf : f ∈ oGe 𝕜 (V.dataHat K) (-1)) (hs : ∀ m, f.1 m ≠ 0 → m ∈ M₀) : V.AdmP pol (support f.1) :=
  admP_of_admHat f.2 (b := 0) (c := -1) (fun m hm => by
      have := hf m hm
      have : (0 : ℤ) ≤ m.p.degree := Int.natCast_nonneg _
      unfold Mon.dg; omega) (fun m hm => by rw [add_zero]; exact h.period m (hs m hm)) fun hp m hm => by
    linarith [h.area hp m (hs m hm), V.act_nonneg m.q]

namespace HatOver

variable {M₀ : Set (Mon O)} {F : V.HatOver K 𝕜}

open Classical in
/-- The part of a series with the property `P`. -/
def part (P : Mon O → Prop) (F : V.HatOver K 𝕜) : V.HatOver K 𝕜 := ⟨fun m => if P m then F.1 m else 0, (V.dataHat K).adm_mono (fun _ hm => (ite_ne_right_iff.1 hm).2) F.2⟩

theorem part_ne {P : Mon O → Prop} {m : Mon O} (h : (part P F).1 m ≠ 0) : P m ∧ F.1 m ≠ 0 := by
  classical exact ite_ne_right_iff.1 h

theorem part_add (P : Mon O → Prop) : part P F + part (fun m => ¬ P m) F = F := HatOver.ext fun m => by
  change (part P F).1 m + (part (fun m => ¬ P m) F).1 m = F.1 m
  by_cases h : P m
  · rw [show (part P F).1 m = F.1 m from if_pos h, show (part (fun m => ¬ P m) F).1 m = 0 from if_neg (not_not.2 h), add_zero]
  · rw [show (part P F).1 m = 0 from if_neg h, show (part (fun m => ¬ P m) F).1 m = F.1 m from if_pos h, zero_add]

theorem ExpData.part (h : ExpData M₀ F) (P : Mon O → Prop) : ExpData M₀ (HatOver.part P F) where
  elem := h.elem
  supp m hm := h.supp m (part_ne hm).2
  even := HatOver.ext fun m => by
    classical
    have h1 : chi 𝕜 (V.mpar m) * F.1 m = F.1 m := congrArg (fun f : V.HatOver K 𝕜 => f.1 m) h.even
    change chi 𝕜 (V.mpar m) * (if P m then F.1 m else 0) = if P m then F.1 m else 0
    split_ifs
    · exact h1
    · exact mul_zero _
  low m hm := h.low m (part_ne hm).2

/-- **The terms of `F` without letters `p` can be left out**: `H₀ U = U H₁` holds for `U = :e^{F'}:`, where `F'` consists of the terms with letters `p`. The other terms have no letters at all, so they are central. -/
theorem intertwines_part (h : ExpData M₀ F) (hp : ∀ m ∈ M₀, m.p = 0 → m.q = 0) {H₀ H₁ : V.HatOver K 𝕜} (e : H₀ * nexp h = nexp h * H₁) :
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
  have c1 : ∀ f : V.HatOver K 𝕜, nexp hG * f = nprod (nexp hG) f := fun f => mul_eq_nprod (Or.inl fun m hm => (h1 m hm).1)
  have c2 : ∀ f : V.HatOver K 𝕜, f * nexp hG = nprod f (nexp hG) := fun f => mul_eq_nprod (Or.inr fun m hm => (h1 m hm).2)
  have c : ∀ f : V.HatOver K 𝕜, nexp hG * f = f * nexp hG := fun f => by rw [c1, c2, hG.par_nexp.nprod_comm]
  have e1 : nexp h = nexp hG * nexp hF' := by
    rw [c, c2]
    have h2 : ExpData M₀ (part (fun m => m.p ≠ 0) F + part (fun m => ¬ m.p ≠ 0) F) := by rw [part_add]; exact h
    rw [← nexp_add hF' hG h2]
    congr 1
    exact (part_add _).symm
  rw [e1, ← mul_assoc, ← c, mul_assoc, mul_assoc] at e
  have e2 := congrArg (fun f => (↑(nexpUnit hG)⁻¹ : V.HatOver K 𝕜) * f) e
  simpa only [← nexpUnit_val hG, Units.inv_mul_cancel_left] using e2

end HatOver

namespace WPOver

variable {M₀ : Set (Mon O)} {h₀ h₁ : HbarHam (hbarPartOver 𝕜 s (isWeyl_dataHat V K))}

/-- **The invariance of the homology on the Weyl algebra of the source.** Let `H₀` and `H₁` be related by one exponential, `H₀ U = U H₁` with `U = :e^F:` (`HatOver.ExpRel`), and let the monomials in `M₀` satisfy the conditions `HasPeriods` on the periods. Then `H₀`, `H₁` lie in `WPOver V 𝕜 pol`, and the homology rings of `[H₀, ·]` and `[H₁, ·]` on its part `W₊` are isomorphic as algebras over the series in `t_i`, `ħ` and `T`, by an isomorphism which preserves the parity. -/
theorem isoOverCoeff (hp : HasPeriods V pol M₀) (r : HatOver.ExpRel M₀ h₀ h₁) :
    (h₀.toPOver (hp.admP h₀.H_mem_oGe r.supp₀)).IsoOverCoeff (h₁.toPOver (hp.admP h₁.H_mem_oGe r.supp₁)) := by
  obtain ⟨F, h, hs, e⟩ := r.exists_exp
  have k₀ := hp.admP h₀.H_mem_oGe r.supp₀
  have k₁ := hp.admP h₁.H_mem_oGe r.supp₁
  have hq : ∀ m ∈ M₀, m.p = 0 → m.q = 0 := fun m hm h0 => by
    by_contra h1
    have h2 := hp.period m hm
    rw [h0, show V.act 0 = 0 from Finsupp.sum_zero_index] at h2
    exact absurd h2 (not_le.2 (Vars.act_pos h1))
  have hF := h.part fun m => m.p ≠ 0
  have e' := HatOver.intertwines_part h hq e
  have i := HatOver.intertwines_nexp hF e'
  have hF' : HatOver.Has (PeriodMon V pol) (HatOver.part (fun m => m.p ≠ 0) F) := fun m hm => by
    have h1 := HatOver.part_ne hm
    have h2 := h.low m h1.2
    have h3 : 0 < m.p.degree := Nat.pos_of_ne_zero fun h => h1.1 ((Finsupp.degree_eq_zero_iff _).1 h)
    exact ⟨by unfold Mon.dg; omega, hp.period m (h.supp m h1.2), fun k => hp.area k m (h.supp m h1.2)⟩
  have s1 : V.AdmP pol (support (HatOver.nexpUnit hF : V.HatOver K 𝕜).1) := by rw [HatOver.nexpUnit_val]; exact (hF'.nexp isClosedProp_periodMon hF).admP
  have s2 := (hF'.nexp_inv isClosedProp_periodMon hF).admP
  have m1 : ∀ {f g f' : V.HatOver K 𝕜} (a : V.AdmP pol (support f.1)) (b : V.AdmP pol (support g.1)) (c : V.AdmP pol (support f'.1)), f * g = f' → HatOver.toP f a * HatOver.toP g b = HatOver.toP f' c := fun a b c h =>
    Subtype.ext ((over_mul_val_congr (D := V.dataP pol) (D' := V.dataHat K) rfl rfl rfl).trans (congrArg (fun f : V.HatOver K 𝕜 => f.1) h))
  have o1 : V.AdmP pol (support (1 : V.HatOver K 𝕜).1) := (HatOver.Has.one isClosedProp_periodMon).admP
  have o2 : HatOver.toP (1 : V.HatOver K 𝕜) o1 = (1 : WPOver V 𝕜 pol) := by
    rw [← oHT_zero (𝕜 := 𝕜) (isWeyl_dataP V pol)]
    refine Subtype.ext (Eq.trans ?_ (oHT_val (isWeyl_dataHat V K) (isWeyl_dataP V pol) 0 0))
    exact congrArg Subtype.val (oHT_zero (𝕜 := 𝕜) (isWeyl_dataHat V K)).symm
  let U : (WPOver V 𝕜 pol)ˣ := ⟨HatOver.toP _ s1, HatOver.toP _ s2, (m1 _ _ o1 (HatOver.nexpUnit hF).mul_inv).trans o2, (m1 _ _ o1 (HatOver.nexpUnit hF).inv_mul).trans o2⟩
  have hs' : HasNoQ s (HatOver.part (fun m => m.p ≠ 0) F) := fun m hm => hs m (HatOver.part_ne hm).2
  have n1 : HasNoQ s U.1 := by
    have := HatOver.hasNoQ_nexp hF hs'
    rw [← HatOver.nexpUnit_val hF] at this
    exact this
  have n2 : HasNoQ s (U⁻¹).1 := HatOver.hasNoQ_nexpUnit_inv hF hs'
  have hU : ∀ f, conj U f ∈ oGe 𝕜 (V.dataP pol) 0 ↔ f ∈ oGe 𝕜 (V.dataP pol) 0 := fun f => by
    refine ⟨fun hf => ?_, fun hf => WPOver.mul_mul_mem (u' := ↑(HatOver.nexpUnit hF)⁻¹) (v' := HatOver.nexpUnit hF) rfl rfl (fun g hg => (HatOver.conj_nexpUnit_mem_oGe_iff hF).2 hg) hf⟩
    have h1 : (U : WPOver V 𝕜 pol) * conj U f * ↑U⁻¹ = f := by rw [conj_apply]; simp [mul_assoc]
    rw [← h1]
    refine WPOver.mul_mul_mem (u' := HatOver.nexpUnit hF) (v' := ↑(HatOver.nexpUnit hF)⁻¹) rfl rfl (fun g hg => (HatOver.conj_nexpUnit_mem_oGe_iff hF).1 ?_) hf
    rw [conj_apply]; simpa [mul_assoc] using hg
  have hI : Intertwines (h₀.toPOver k₀).toHam (h₁.toPOver k₁).toHam U :=
    ⟨Subtype.ext (congrArg (fun f : V.HatOver K 𝕜 => f.1) i.even), Subtype.ext ((over_mul_val_congr (D := V.dataP pol) (D' := V.dataHat K) rfl rfl rfl).trans ((congrArg (fun f : V.HatOver K 𝕜 => f.1) i.eq).trans (over_mul_val_congr (D := V.dataP pol) (D' := V.dataHat K) rfl rfl rfl).symm))⟩
  exact HbarHam.isoOverCoeff_of_conj (HbarHam.conj_mem_posOver_iff n1 n2 hU) n1 hI

end WPOver

end SFT.Weyl

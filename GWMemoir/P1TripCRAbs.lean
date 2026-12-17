import GWMemoir.NTPatchAbs2
import GWMemoir.NTTransAbs
import GWMemoir.SaFibSection

/-!
# A factor of moduli that does not enter the section: the conclusions at the centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23, 4.25 (pp. 102–121) and Theorem 1.12 (p. 9).  A filled section `f` on `V ⊕ E` (gluing
parameters in `V`) with `PFCore V U f n` and the flatness and kernel conditions of
`GWMemoir.nt_transversal` at the centre gives, for an open set `Λ₀` of a finite-dimensional
space `Λ` of moduli which do not enter the section (a cross-ratio which moves a marked point
of a ghost component) and a centre `κ₀ ∈ Λ₀`, the section `g(λ, p, x) = f(p, x)` on
`(Λ × V) ⊕ E`, with `κ = κ₀ + λ`, on the domain `{κ₀ + λ ∈ Λ₀, (p, x) ∈ U}`.  It satisfies
`PFCore` with the index `n + dim Λ` (`GWMemoir.PFCore.addTrivial`, restricted to the smaller
domain); at the centre its linearization is onto with kernel `Λ ⊕ V ⊕ K`.

The centre `κ₀ ∈ Λ₀` is arbitrary, so the statement at the zeros over `p = 0` near the centre
holds near every `κ ∈ Λ₀`.

## Main results

* `PFCore.p1trc_restrict`: `PFCore` on an open subset containing `0`;
* `p1trcDom Λ₀ κ₀ U`, `PFCore.p1trc_addTrivial`: the index `n + dim Λ`;
* `p1trc_derivOpAt`: `D g(x) q = D f(pr x)(pr q)`;
* `P1TripCRMain`: the conclusions at the centre, with the index `n` and the dimension `dk` of
  the kernel;
* **`p1trc_main_abs`**: `P1TripCRMain` with the index `n + dim Λ` and kernel `Λ ⊕ V ⊕ K` of
  dimension `dim Λ + dim V + dim K`;
* `p1trc_main_abs_witness`: the hypotheses can be met (the projection model of
  `GWMemoir.nt_transversal_witness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {E F : ScBanach}

/-! ## 1. A smaller domain -/

lemma p1trc_zero_mem_lvl {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set ((parDom W E) 0)} (h0 : (0 : (parDom W E) 0) ∈ U) :
    (0 : (parDom W E) 1) ∈ (parDom W E).lvlSet U 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]; exact h0

/-- **`PFCore` on an open subset containing the centre.** -/
theorem PFCore.p1trc_restrict {U U' : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (h : PFCore V U f n) (hU' : IsOpen U') (hsub : U' ⊆ U) (h0 : (0 : (parDom V E) 0) ∈ U') :
    PFCore V U' f n := by
  obtain ⟨hgs, h47, h423, h425, x₀, hx₀, hs₀, hn⟩ := h
  have hD : IsScDomain (parDom V E) U' := (relOpen_of_isOpen hU').isScDomain
  refine ⟨hgs.of_subset hD hsub, h47.of_subset hD hsub, h423.of_subset hD hsub hgs,
    h425.of_subset hD hsub hgs.isSc1, 0, p1trc_zero_mem_lvl h0,
    (parDom V E).zero_mem_smoothLvl_one, ?_⟩
  rw [derivOpAt_eq_of_subset hD hsub hgs, h423.1.2 _ _ _ x₀ hx₀ hs₀, hn]

/-! ## 2. The domain with the factor `Λ₀` -/

/-- The domain `{(λ, p, x) | κ₀ + λ ∈ Λ₀, (p, x) ∈ U}` in `(Λ × V) ⊕ E`. -/
def p1trcDom (Λ₀ : Set Λ) (κ₀ : Λ) (U : Set ((parDom V E) 0)) :
    Set ((parDom (Λ × V) E) 0) :=
  {z | κ₀ + z.1.1 ∈ Λ₀} ∩ (parPr Λ V E 0) ⁻¹' U

section Dom

variable {Λ₀ : Set Λ} {κ₀ : Λ} {U : Set ((parDom V E) 0)}

lemma p1trcDom_isOpen (hU : IsOpen U) (hΛ : IsOpen Λ₀) : IsOpen (p1trcDom Λ₀ κ₀ U) :=
  (hΛ.preimage (continuous_const.add (continuous_fst.comp continuous_fst))).inter
    (hU.preimage (parPr Λ V E 0).continuous)

lemma p1trcDom_sub : p1trcDom Λ₀ κ₀ U ⊆ (parPr Λ V E 0) ⁻¹' U := fun _ hz => hz.2

lemma p1trcDom_zero_mem (hκ : κ₀ ∈ Λ₀) (h0 : (0 : (parDom V E) 0) ∈ U) :
    (0 : (parDom (Λ × V) E) 0) ∈ p1trcDom Λ₀ κ₀ U := by
  refine ⟨?_, h0⟩
  change κ₀ + (0 : Λ) ∈ Λ₀
  rw [add_zero]; exact hκ

lemma p1trcDom_zero_mem_lvl (hκ : κ₀ ∈ Λ₀) (h0 : (0 : (parDom V E) 0) ∈ U) :
    (0 : (parDom (Λ × V) E) 1) ∈ (parDom (Λ × V) E).lvlSet (p1trcDom Λ₀ κ₀ U) 1 :=
  p1trc_zero_mem_lvl (p1trcDom_zero_mem hκ h0)

lemma p1trcDom_isScDomain (hU : IsOpen U) (hΛ : IsOpen Λ₀) :
    IsScDomain (parDom (Λ × V) E) (p1trcDom Λ₀ κ₀ U) :=
  (relOpen_of_isOpen (p1trcDom_isOpen hU hΛ)).isScDomain

end Dom

/-! ## 3. The section with the factor `Λ₀` -/

/-- The section `g(λ, p, x) = f(p, x)` does not depend on `λ`. -/
lemma p1trc_comp_apply (f : (parDom V E) 0 → F 0) (z : (parDom (Λ × V) E) 0) :
    (f ∘ parPr Λ V E 0) z = f (z.1.2, z.2) := rfl

/-- **A factor of moduli which does not enter the section**: if `f` on `V ⊕ E` satisfies
`PFCore V U f n` on an open `U ∋ 0`, then `(λ, p, x) ↦ f(p, x)` satisfies `PFCore` on
`{κ₀ + λ ∈ Λ₀, (p, x) ∈ U}`, `Λ₀` open, `κ₀ ∈ Λ₀`, with the index `n + dim Λ`. -/
theorem PFCore.p1trc_addTrivial {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (h : PFCore V U f n) (hU : IsOpen U) (h0 : (0 : (parDom V E) 0) ∈ U) {Λ₀ : Set Λ}
    (hΛ : IsOpen Λ₀) {κ₀ : Λ} (hκ : κ₀ ∈ Λ₀) :
    PFCore (Λ × V) (p1trcDom Λ₀ κ₀ U) (f ∘ parPr Λ V E 0) (n + finrank ℝ Λ) :=
  (h.addTrivial Λ hU).p1trc_restrict (p1trcDom_isOpen hU hΛ) p1trcDom_sub
    (p1trcDom_zero_mem hκ h0)

/-- **The linearizations of `(λ, p, x) ↦ f(p, x)`**: `D g(x) q = D f(pr x)(pr q)`. -/
theorem p1trc_derivOpAt {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} (hU : IsOpen U)
    {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) {κ₀ : Λ} (hgs : IsScSmooth U f)
    (hgs' : IsScSmooth (p1trcDom Λ₀ κ₀ U) (f ∘ parPr Λ V E 0))
    {x : (parDom (Λ × V) E) 1} (hx : x ∈ (parDom (Λ × V) E).lvlSet (p1trcDom Λ₀ κ₀ U) 1)
    (hs : x ∈ (parDom (Λ × V) E).smoothLvl 1) (q : (parDom (Λ × V) E) 0) :
    derivOpAt hgs' hx hs 0 q =
      derivOpAt hgs (nt_mem_lvlSet_pr.1 ((parDom (Λ × V) E).lvlSet_mono p1trcDom_sub 1 hx))
        (nt_mem_smoothLvl_pr hs) 0 (parPr Λ V E 0 q) := by
  have hB := nt_isScSmooth_pr (Λ := Λ) hU hgs
  have e1 : hgs' = hB.of_subset (p1trcDom_isScDomain hU hΛ) p1trcDom_sub := rfl
  subst e1
  rw [derivOpAt_eq_of_subset (p1trcDom_isScDomain hU hΛ) p1trcDom_sub hB, derivOpAt_zero,
    derivOpAt_zero,
    nt_scDeriv_pr hU hB hgs ((parDom (Λ × V) E).lvlSet_mono p1trcDom_sub 1 hx)]
  rfl

/-! ## 4. The conclusions at the centre -/

/-- **The conclusions at the centre for the section `g(λ, p, x) = f(p, x)`** on
`U' = {κ₀ + λ ∈ Λ₀, (p, x) ∈ U}`, with the index `n`, the kernel `Λ ⊕ V ⊕ K` of dimension `dk`
(`hx0`: the centre lies in `U'`): `g(0) = 0`; `PFCore` and Propositions 4.7, 4.8, 4.23, 4.25
with index `n` on `U'`; at the centre the linearization is sc-Fredholm of index `n`, onto, with
kernel `Λ ⊕ V ⊕ K` of dimension `dk`, vanishing on `Λ ⊕ V ⊕ 0`; near the centre every zero of
`g` on `λ = 0, p = 0` is a smooth point at which the linearization is onto with kernel of
dimension `dk`. -/
def P1TripCRMain (Λ₀ : Set Λ) (κ₀ : Λ) (U : Set ((parDom V E) 0)) (f : (parDom V E) 0 → F 0)
    (hx0 : (0 : (parDom (Λ × V) E) 1) ∈ (parDom (Λ × V) E).lvlSet (p1trcDom Λ₀ κ₀ U) 1)
    (K : Submodule ℝ (E 0)) (n : ℤ) (dk : ℕ) : Prop :=
  (f ∘ parPr Λ V E 0) 0 = 0 ∧
  PFCore (Λ × V) (p1trcDom Λ₀ κ₀ U) (f ∘ parPr Λ V E 0) n ∧
  P1NCProps (p1trcDom Λ₀ κ₀ U) (f ∘ parPr Λ V E 0) (parA (Λ × V) E) (parH (Λ × V) E) n ∧
  ∃ hgs : IsScSmooth (p1trcDom Λ₀ κ₀ U) (f ∘ parPr Λ V E 0),
    IsScFredholm (derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one) ∧
    scIndex (derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one) = n ∧
    (Surjective (derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one 0) ∧
      LinearMap.ker (derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one 0 :
          (parDom (Λ × V) E) 0 →ₗ[ℝ] F 0) = (⊤ : Submodule ℝ (Λ × V)).prod K ∧
      finrank ℝ (LinearMap.ker (derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one 0 :
          (parDom (Λ × V) E) 0 →ₗ[ℝ] F 0)) = dk ∧
      (∀ v ∈ K, derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one 0
        ((0 : Λ × V), v) = 0) ∧
      ∀ q : Λ × V, derivOpAt hgs hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one 0 (q, 0) = 0) ∧
    ∃ ρ > 0, ∀ z : (parDom (Λ × V) E) 0, z ∈ p1trcDom Λ₀ κ₀ U → z ∈ parH (Λ × V) E →
      ‖z‖ < ρ → (f ∘ parPr Λ V E 0) z = 0 →
      ∃ (x : (parDom (Λ × V) E) 1) (hx : x ∈ (parDom (Λ × V) E).lvlSet (p1trcDom Λ₀ κ₀ U) 1)
        (hs : x ∈ (parDom (Λ × V) E).smoothLvl 1),
        (parDom (Λ × V) E).toBase 1 x = z ∧ Surjective (derivOpAt hgs hx hs 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 :
          (parDom (Λ × V) E) 0 →ₗ[ℝ] F 0)) = dk

lemma P1TripCRMain.congr {Λ₀ : Set Λ} {κ₀ : Λ} {U : Set ((parDom V E) 0)}
    {f : (parDom V E) 0 → F 0}
    {hx0 : (0 : (parDom (Λ × V) E) 1) ∈ (parDom (Λ × V) E).lvlSet (p1trcDom Λ₀ κ₀ U) 1}
    {K : Submodule ℝ (E 0)} {n n' : ℤ} {dk dk' : ℕ} (h : P1TripCRMain Λ₀ κ₀ U f hx0 K n dk)
    (hn : n = n') (hk : dk = dk') : P1TripCRMain Λ₀ κ₀ U f hx0 K n' dk' := by
  subst hn hk; exact h

/-- **The conclusions at the centre with a factor of moduli which does not enter the
section**: let `f` on `V ⊕ E` vanish at `0`, satisfy `PFCore V U f n` on an open `U ∋ 0` with
`n = dim V + dim K`, and let its linearization at `0` vanish on `V ⊕ 0` and have kernel `0 ⊕ K`
on `0 ⊕ E`.  Then for `Λ₀` open, `κ₀ ∈ Λ₀`, the section `g(λ, p, x) = f(p, x)` on
`{κ₀ + λ ∈ Λ₀, (p, x) ∈ U}` satisfies `P1TripCRMain` with the index `n + dim Λ`: at the centre
its linearization is onto with kernel `Λ ⊕ V ⊕ K`, of dimension `dim Λ + dim V + dim K`. -/
theorem p1trc_main_abs {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (hU : IsOpen U) (h0 : (0 : (parDom V E) 0) ∈ U) (hf0 : f 0 = 0) (hcore : PFCore V U f n)
    {K : Submodule ℝ (E 0)} [FiniteDimensional ℝ K]
    (hn : n = ((finrank ℝ V + finrank ℝ K : ℕ) : ℤ))
    (hflat : ∀ (hgs : IsScSmooth U f) (p : V),
      derivOpAt hgs (p1trc_zero_mem_lvl h0) (parDom V E).zero_mem_smoothLvl_one 0 (p, 0) = 0)
    (hker : ∀ (hgs : IsScSmooth U f) (v : E 0),
      derivOpAt hgs (p1trc_zero_mem_lvl h0) (parDom V E).zero_mem_smoothLvl_one 0
        ((0 : V), v) = 0 ↔ v ∈ K)
    {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) {κ₀ : Λ} (hκ : κ₀ ∈ Λ₀) :
    P1TripCRMain Λ₀ κ₀ U f (p1trcDom_zero_mem_lvl hκ h0) K (n + finrank ℝ Λ)
      (finrank ℝ Λ + finrank ℝ V + finrank ℝ K) := by
  have hO := p1trcDom_isOpen (κ₀ := κ₀) hU hΛ
  have h0' := p1trcDom_zero_mem (V := V) (E := E) hκ h0
  have hx0 := p1trcDom_zero_mem_lvl (V := V) (E := E) hκ h0
  have hc' := hcore.p1trc_addTrivial hU h0 hΛ hκ
  have hP := hc'.props hO h0'
  obtain ⟨hgsf, -⟩ := hcore
  have hidx : n + (finrank ℝ Λ : ℤ) = ((finrank ℝ (Λ × V) + finrank ℝ K : ℕ) : ℤ) := by
    rw [hn, Module.finrank_prod]; push_cast; ring
  have hP' := hP
  rw [hidx] at hP'
  obtain ⟨hgs, ⟨hkerD, hsurj, hfr⟩, ρ, hρ, H⟩ := nt_transversal (K := K) hP' hx0
    (fun hgs q => by
      rw [p1trc_derivOpAt hU hΛ hgsf hgs]; exact hflat hgsf q.2)
    (fun hgs v => by
      rw [p1trc_derivOpAt hU hΛ hgsf hgs]; exact hker hgsf v)
  obtain ⟨hgs'', -, -, -, -, hidxF⟩ := id hP
  have hF := hidxF 0 hx0 (parDom (Λ × V) E).zero_mem_smoothLvl_one
  rw [Module.finrank_prod] at hfr H
  refine ⟨by change f (parPr Λ V E 0 0) = 0; rw [map_zero]; exact hf0, hc', hP, hgs, hF.1,
    hF.2, ⟨hsurj, hkerD, hfr, fun v hv => ?_, fun q => ?_⟩, ρ, hρ, H⟩
  · rw [p1trc_derivOpAt hU hΛ hgsf hgs]; exact (hker hgsf v).2 hv
  · rw [p1trc_derivOpAt hU hΛ hgsf hgs]; exact hflat hgsf q.2

variable (V Λ) in
/-- **The hypotheses of `p1trc_main_abs` can be met** for every finite-dimensional `K ⊂ E` of
smooth points, every open `Λ₀` and `κ₀ ∈ Λ₀`: the projection model `(p, v) ↦ P_G v` of
`GWMemoir.nt_transversal_witness`. -/
theorem p1trc_main_abs_witness (E : ScBanach) (K : Submodule ℝ (E 0)) [FiniteDimensional ℝ K]
    (hK : K ≤ E.smooth) {Λ₀ : Set Λ} (hΛ : IsOpen Λ₀) {κ₀ : Λ} (hκ : κ₀ ∈ Λ₀) :
    ∃ (F : ScBanach) (U : Set ((parDom V E) 0)) (f : (parDom V E) 0 → F 0)
      (h0 : (0 : (parDom V E) 0) ∈ U),
      P1TripCRMain Λ₀ κ₀ U f (p1trcDom_zero_mem_lvl hκ h0) K
        (((finrank ℝ V + finrank ℝ K : ℕ) : ℤ) + finrank ℝ Λ)
        (finrank ℝ Λ + finrank ℝ V + finrank ℝ K) := by
  obtain ⟨G, hG⟩ := E.proposition_1_1_7 K hK
  have h := hG.symm
  have h0 : (0 : (parDom V E) 0) ∈ parU V E 1 := by
    change ‖(0 : V)‖ < 1
    rw [norm_zero]; exact one_pos
  exact ⟨h.left, parU V E 1, parMap fun _ : V => p1ncfProj h, h0,
    p1trc_main_abs isOpen_parU h0 (by simp [parMap]) (nt_proj_core h) rfl
      (fun hgs => (nt_proj_flat_ker h hgs).1) (fun hgs => (nt_proj_flat_ker h hgs).2) hΛ hκ⟩

end GWMemoir

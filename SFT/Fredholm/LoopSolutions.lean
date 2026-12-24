import GWMemoir.General.NeckOps

/-!
# The equation `½ (∂_s + J ∂_t + S(t)) h = G` on `ℝ × S¹`, for a class of loops

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248,
no. 1179, Proposition 4.15 (the case `S = 0`).

* `dbarS J S h = ½ (∂_s h + J ∂_t h + S(t) h)`; its behaviour under translations and reflections.
* **`LoopClass J pr ρ 𝒮`**: a set `𝒮` of loops `S`, closed under rotations, such that for the weights `0 < δ < ρ` the equation has exactly one solution
  which tends to `0` for `s → ∞` and to a constant in the image of the projection `pr` for `s → -∞`, with bounds independent of `S ∈ 𝒮`.  At a node
  `𝒮 = {0}` and `pr = 1`; at a periodic orbit `𝒮` consists of the rotations of one loop, and the image of `pr` is the kernel of the asymptotic operator.
* `loopSol`: the solution with its constant; **`LoopClass.uniCyl_loopSol`**: bounds for families with an arbitrary index set.
* **`loopClass_zero`**: the case `S = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace SFT.Fredholm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. The operator -/

/-- `½ (∂_s h + J ∂_t h + S(t) h)`. -/
def dbarS (J : E →L[ℝ] E) (S : ℝ → E →L[ℝ] E) (h : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  dbarC J h p + (1 / 2 : ℝ) • S p.2 (h p)

section Op

variable {J : E →L[ℝ] E} {S : ℝ → E →L[ℝ] E} {h h' : ℝ × ℝ → E} {p : ℝ × ℝ}

theorem dbarS_zero : dbarS J (fun _ => 0) h p = dbarC J h p := by simp [dbarS]

theorem dbarS_reflect (J : E →L[ℝ] E) (S : ℝ → E →L[ℝ] E) (h : ℝ × ℝ → E) (c p : ℝ × ℝ) :
    dbarS J (fun t => -S (c.2 - t)) (fun q => h (c - q)) p = -dbarS J S h (c - p) := by
  rw [dbarS, dbarS, dbarC_reflect]
  simp only [neg_apply, Prod.snd_sub]
  module

theorem dbarS_shift (J : E →L[ℝ] E) (S : ℝ → E →L[ℝ] E) (h : ℝ × ℝ → E) (c p : ℝ × ℝ) :
    dbarS J (fun t => S (t + c.2)) (fun q => h (q + c)) p = dbarS J S h (p + c) := by
  rw [dbarS, dbarS, dbarC_shift]; rfl

theorem dbarS_add (d : DifferentiableAt ℝ h p) (d' : DifferentiableAt ℝ h' p) :
    dbarS J S (fun q => h q + h' q) p = dbarS J S h p + dbarS J S h' p := by
  rw [dbarS, dbarS, dbarS, dbarC_add d d', map_add]; module

theorem dbarS_sub (d : DifferentiableAt ℝ h p) (d' : DifferentiableAt ℝ h' p) :
    dbarS J S (fun q => h q - h' q) p = dbarS J S h p - dbarS J S h' p := by
  rw [dbarS, dbarS, dbarS, dbarC_sub d d', map_sub]; module

theorem dbarS_const_smul (c : ℝ) (p : ℝ × ℝ) : dbarS J S (fun q => c • h q) p = c • dbarS J S h p := by
  rw [dbarS, dbarS, dbarC_const_smul, map_smul]; module

theorem dbarS_add_const {c : E} (hc : ∀ t, S t c = 0) (p : ℝ × ℝ) :
    dbarS J S (fun q => h q + c) p = dbarS J S h p := by
  rw [dbarS, dbarS, dbarC_add_const, map_add, hc, add_zero]

theorem dbarS_congr (e : h =ᶠ[𝓝 p] h') : dbarS J S h p = dbarS J S h' p := by
  rw [dbarS, dbarS, dbarC_congr e, e.self_of_nhds]

end Op

/-! ## 2. Classes of loops -/

/-- `x = (c, h)` solves `½ (∂_s + J ∂_t + S) h = G`, with `h → 0` for `s → ∞` and `h → -2c` for `s → -∞`, `c` in the image of `pr`. -/
def IsLoopSol (J : E →L[ℝ] E) (S : ℝ → E →L[ℝ] E) (pr : E →L[ℝ] E) (G : ℝ × ℝ → E) (x : E × (ℝ × ℝ → E)) : Prop :=
  pr x.1 = x.1 ∧ ∃ δ, 0 < δ ∧ AsymClass 3 δ x.1 x.2 ∧ ∀ p, dbarS J S x.2 p = G p

/-- **A class of loops** for which the equation is solvable, uniformly, for the weights `0 < δ < ρ`. -/
structure LoopClass (J pr : E →L[ℝ] E) (ρ : ℝ) (𝒮 : Set (ℝ → E →L[ℝ] E)) : Prop where
  J_sq : ∀ v, J (J v) = -v
  ρ_pos : 0 < ρ
  pr_pr : ∀ v, pr (pr v) = pr v
  smooth : UniSmooth (fun _ _ => 1) fun (S : 𝒮) (x : ℝ × ℝ) => S.1 x.2
  S_pr : ∀ S ∈ 𝒮, ∀ t v, S t (pr v) = 0
  rot : ∀ S ∈ 𝒮, ∀ r : ℝ, (fun t => S (t + r)) ∈ 𝒮
  unique : ∀ S ∈ 𝒮, ∀ δ, 0 < δ → δ < ρ → ∀ (c : E) (h : ℝ × ℝ → E), pr c = c → AsymClass 3 δ c h →
    (∀ p, dbarS J S h p = 0) → h = 0 ∧ c = 0
  exists_sol : ∀ {κ : Type} (S : κ → 𝒮) {G : κ → ℝ × ℝ → E} {k : ℕ} {δ : ℝ}, 0 < δ → δ < ρ → 2 ≤ k → UniCyl k δ G →
    ∃ (c : κ → E) (h : κ → ℝ × ℝ → E), (∀ i, pr (c i) = c i) ∧ (∀ i p, dbarS J (S i).1 (h i) p = G i p) ∧
      (∃ C, ∀ i, ‖c i‖ ≤ C) ∧ UniCyl (k + 1) δ fun i p => h i p + (2 * stdCutoff p.1) • c i

open Classical in
/-- **The solution** `(c, h)`; `0` if there is none. -/
def loopSol (J : E →L[ℝ] E) (S : ℝ → E →L[ℝ] E) (pr : E →L[ℝ] E) (G : ℝ × ℝ → E) : E × (ℝ × ℝ → E) :=
  if h : ∃ x, IsLoopSol J S pr G x then h.choose else 0

namespace IsLoopSol

variable {J pr : E →L[ℝ] E} {S : ℝ → E →L[ℝ] E} {G G' : ℝ × ℝ → E} {x y : E × (ℝ × ℝ → E)}

theorem differentiable (hx : IsLoopSol J S pr G x) : Differentiable ℝ x.2 := by
  obtain ⟨-, δ, h0, h2, h3⟩ := hx
  exact (h2.contDiff_one le_rfl).differentiable (by simp)

theorem periodic (hx : IsLoopSol J S pr G x) (s t : ℝ) : x.2 (s, t + 1) = x.2 (s, t) := by
  obtain ⟨-, δ, h0, h2, h3⟩ := hx
  have := h2.per s t
  simpa using this

theorem eqn (hx : IsLoopSol J S pr G x) (p : ℝ × ℝ) : dbarS J S x.2 p = G p := by
  obtain ⟨-, δ, h0, h2, h3⟩ := hx
  exact h3 p

theorem add (hx : IsLoopSol J S pr G x) (hy : IsLoopSol J S pr G' y) : IsLoopSol J S pr (fun p => G p + G' p) (x + y) := by
  have d1 := hx.differentiable
  have d2 := hy.differentiable
  obtain ⟨p1, δ, h0, h2, h3⟩ := hx
  obtain ⟨p1', δ', h0', h2', h3'⟩ := hy
  have a := h2.mono le_rfl (lt_min h0 h0').le (min_le_left δ δ')
  have b := h2'.mono le_rfl (lt_min h0 h0').le (min_le_right δ δ')
  refine ⟨by rw [Prod.fst_add, map_add, p1, p1'], min δ δ', lt_min h0 h0', ?_, fun p => ?_⟩
  · have := CylClass.add a b
    have e : (fun p => x.2 p + (2 * stdCutoff p.1) • x.1 + (y.2 p + (2 * stdCutoff p.1) • y.1)) =
        fun p => (x + y).2 p + (2 * stdCutoff p.1) • (x + y).1 := by
      funext p; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, smul_add]; abel
    rw [e] at this
    exact this
  · change _ = G p + G' p
    rw [← h3, ← h3']; exact dbarS_add (d1 p) (d2 p)

theorem smul (c : ℝ) (hx : IsLoopSol J S pr G x) : IsLoopSol J S pr (fun p => c • G p) (c • x) := by
  obtain ⟨p1, δ, h0, h2, h3⟩ := hx
  refine ⟨by rw [Prod.smul_fst, map_smul, p1], δ, h0, ?_, fun p => ?_⟩
  · have := CylClass.const_smul c h2
    have e : (fun p => c • (x.2 p + (2 * stdCutoff p.1) • x.1)) =
        fun p => (c • x).2 p + (2 * stdCutoff p.1) • (c • x).1 := by
      funext p; simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply]; module
    rw [e] at this
    exact this
  · change _ = c • G p
    rw [← h3]; exact dbarS_const_smul c p

/-- The reflection `(s, t) ↦ (-s, -t)`, for the loop `-S(-t)`. -/
theorem reflect (hS : ∀ t v, S t (pr v) = 0) (hx : IsLoopSol J S pr G x) :
    IsLoopSol J (fun t => -S (-t)) pr (fun p => G (-p)) (x.1, fun p => -x.2 (-p) - (2 : ℝ) • x.1) := by
  obtain ⟨p1, δ, h0, h2, h3⟩ := hx
  refine ⟨p1, δ, h0, ?_, fun p => ?_⟩
  · have h4 := (CylClass.reflect h2).const_smul (-1)
    have e : (fun p : ℝ × ℝ => (-1 : ℝ) • (x.2 (-p) + (2 * stdCutoff (-p).1) • x.1)) =
        fun p => -x.2 (-p) - (2 : ℝ) • x.1 + (2 * stdCutoff p.1) • x.1 := funext fun p => by
      rw [Prod.fst_neg, stdCutoff_neg]; module
    rw [e] at h4
    exact h4
  · have h5 := dbarS_reflect J S x.2 0 p
    simp only [zero_sub, Prod.snd_zero] at h5
    have h6 : ∀ t, (fun t => -S (-t)) t (-((2 : ℝ) • x.1)) = 0 := fun t => by
      rw [← p1]; simp [hS]
    simp only [sub_eq_add_neg]
    rw [dbarS_add_const h6, show (fun p => -x.2 (-p)) = fun p => (-1 : ℝ) • x.2 (-p) from
      funext fun p => (neg_one_smul _ _).symm, dbarS_const_smul, h5, h3]
    simp

end IsLoopSol

namespace LoopClass

variable {J pr : E →L[ℝ] E} {ρ : ℝ} {𝒮 : Set (ℝ → E →L[ℝ] E)} (H : LoopClass J pr ρ 𝒮) {S : ℝ → E →L[ℝ] E} (hS : S ∈ 𝒮)
  {G G' : ℝ × ℝ → E} {x y : E × (ℝ × ℝ → E)}
include H

theorem const (hS : S ∈ 𝒮) {c : E} (hc : pr c = c) (t : ℝ) : S t c = 0 := by rw [← hc]; exact H.S_pr S hS t c

include hS

theorem eq_zero (hx : IsLoopSol J S pr (fun _ => 0) x) : x = 0 := by
  obtain ⟨p1, δ, h0, h2, h3⟩ := hx
  have hm : 0 < min δ (ρ / 2) := lt_min h0 (half_pos H.ρ_pos)
  have h := H.unique S hS _ hm ((min_le_right _ _).trans_lt (half_lt_self H.ρ_pos)) x.1 x.2 p1
    (h2.mono le_rfl hm.le (min_le_left _ _)) h3
  exact Prod.ext h.2 h.1

theorem sol_unique (hx : IsLoopSol J S pr G x) (hy : IsLoopSol J S pr G y) : x = y := by
  have h1 := hx.add (hy.smul (-1))
  have e : (fun p => G p + (-1 : ℝ) • G p) = fun _ => 0 := funext fun p => by module
  rw [e] at h1
  have h2 := H.eq_zero hS h1
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h2
  exact h2

theorem sol_eq (hx : IsLoopSol J S pr G x) : loopSol J S pr G = x := by
  have h : ∃ x, IsLoopSol J S pr G x := ⟨x, hx⟩
  rw [loopSol, dif_pos h]
  exact H.sol_unique hS h.choose_spec hx

theorem loopSol_zero : loopSol J S pr (fun _ => (0 : E)) = 0 := by
  refine H.sol_eq hS ⟨map_zero _, 1, one_pos, ?_, fun p => ?_⟩
  · simpa [AsymClass] using CylClass.zero (V := E) (k := 3) zero_le_one
  · simp [dbarS, dbarC]

theorem loopSol_spec (h0 : 0 < δ) (h1 : δ < ρ) (hk : 2 ≤ k) (hG : CylClass k δ G) :
    AsymClass (k + 1) δ (loopSol J S pr G).1 (loopSol J S pr G).2 ∧ IsLoopSol J S pr G (loopSol J S pr G) := by
  obtain ⟨c, h, h2, h3, -, h4⟩ := H.exists_sol (fun _ : Unit => ⟨S, hS⟩) h0 h1 hk hG.uni
  have h5 : AsymClass (k + 1) δ (c ()) (h ()) := h4.member ()
  have hs : IsLoopSol J S pr G (c (), h ()) := ⟨h2 (), δ, h0, h5.mono (by omega) h0.le le_rfl, h3 ()⟩
  rw [H.sol_eq hS hs]
  exact ⟨h5, hs⟩

theorem loopSol_smul (h0 : 0 < δ) (h1 : δ < ρ) (hk : 2 ≤ k) (hG : CylClass k δ G) (c : ℝ) :
    loopSol J S pr (fun p => c • G p) = c • loopSol J S pr G :=
  H.sol_eq hS ((H.loopSol_spec hS h0 h1 hk hG).2.smul c)

/-- **The solutions depend linearly on the right-hand side.** -/
theorem loopSol_lin (h0 : 0 < δ) (h1 : δ < ρ) (hk : 2 ≤ k) (hG : CylClass k δ G) (hG' : CylClass k δ G') (r : ℝ) :
    loopSol J S pr (fun p => r • G p + G' p) = r • loopSol J S pr G + loopSol J S pr G' :=
  H.sol_eq hS (((H.loopSol_spec hS h0 h1 hk hG).2.smul r).add (H.loopSol_spec hS h0 h1 hk hG').2)

omit hS in
/-- **Uniform bounds of the solutions**, for families with an arbitrary index set. -/
theorem uniCyl_loopSol (h0 : 0 < δ) (h1 : δ < ρ) (hk : 2 ≤ k) {S : ι → ℝ → E →L[ℝ] E} (hS : ∀ i, S i ∈ 𝒮)
    {G : ι → ℝ × ℝ → E} (hG : UniCyl k δ G) :
    (∃ C, ∀ i, ‖(loopSol J (S i) pr (G i)).1‖ ≤ C) ∧
      UniCyl (k + 1) δ fun i p => (loopSol J (S i) pr (G i)).2 p + (2 * stdCutoff p.1) • (loopSol J (S i) pr (G i)).1 := by
  let g : ι → (ℝ → E →L[ℝ] E) × (ℝ × ℝ → E) := fun i => (S i, G i)
  choose e he using fun t : range g => t.2
  obtain ⟨c, h, h2, h3, ⟨C, hC⟩, h4⟩ := H.exists_sol (fun t : range g => ⟨S (e t), hS _⟩) h0 h1 hk (hG.reindex e)
  have key : ∀ i, loopSol J (S i) pr (G i) = (c ⟨g i, i, rfl⟩, h ⟨g i, i, rfl⟩) := fun i => by
    have h5 := he ⟨g i, i, rfl⟩
    have h6 : S (e ⟨g i, i, rfl⟩) = S i := congrArg Prod.fst h5
    have h7 : G (e ⟨g i, i, rfl⟩) = G i := congrArg Prod.snd h5
    rw [← h6, ← h7]
    have h8 : AsymClass (k + 1) δ (c ⟨g i, i, rfl⟩) (h ⟨g i, i, rfl⟩) := h4.member _
    exact H.sol_eq (hS _) ⟨h2 _, δ, h0, h8.mono (by omega) h0.le le_rfl, h3 _⟩
  refine ⟨⟨C, fun i => by rw [key]; exact hC _⟩, (h4.reindex fun i => (⟨g i, i, rfl⟩ : range g)).congr fun i p => ?_⟩
  rw [key]

end LoopClass

/-! ## 3. The case `S = 0` -/

/-- **The loops at a node**: `S = 0`, all constants, `ρ = 2π`. -/
theorem loopClass_zero {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) : LoopClass J 1 (2 * π) {fun _ => (0 : E →L[ℝ] E)} where
  J_sq := hJ
  ρ_pos := by positivity
  pr_pr _ := rfl
  smooth := by
    have h : UniSmooth (fun _ _ => 1) fun (_ : ({fun _ => 0} : Set (ℝ → E →L[ℝ] E))) (_ : ℝ × ℝ) => (0 : E →L[ℝ] E) :=
      UniSmooth.const (C := 0) fun _ => by simp
    refine cast (congrArg _ (funext fun S => funext fun x => ?_)) h
    have := S.2
    rw [mem_singleton_iff] at this
    rw [this]
  S_pr S hS t v := by rw [mem_singleton_iff.1 hS]; rfl
  rot S hS r := by rw [mem_singleton_iff.1 hS]; rfl
  unique S hS δ h0 h1 c h _ hh he := by
    rw [mem_singleton_iff.1 hS] at he
    have h2 : AsymClass 3 δ (0 : E) (fun _ => (0 : E)) := by
      simpa [AsymClass] using CylClass.zero (V := E) (k := 3) h0.le
    exact solution_unique hJ h0 h1 hh h2 fun p => by rw [← dbarS_zero, he]; simp [dbarC]
  exists_sol S G k δ h0 h1 hk hG := by
    refine ⟨fun i => (dbarSol J (G i)).1, fun i => (dbarSol J (G i)).2, fun _ => rfl, fun i p => ?_, hG.dbarSol hJ h0 h1 hk⟩
    rw [mem_singleton_iff.1 (S i).2, dbarS_zero]
    exact (dbarSol_spec hJ h0 h1 hk (hG.member i)).2.choose_spec.2.2.2 p

end SFT.Fredholm

import GWMemoir.P1Sol1
import GWMemoir.P1Sol7

/-!
# The solutions of the class `[ℙ¹]` with three marked points are in normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 1.5 and
Theorem 1.12, for `ℙ¹ = S²`, the class `[ℙ¹]`, three marked points and arithmetic genus zero.

* `p1so_conf`, `p1so_aut_neg`: automorphisms of `S²` with given values at `e₀, e₁, e₂` or at
  `e₀, -e₂, e₂`.
* `P1soGhost α`: the components on which the map is constant are biholomorphic to `(S², jStd)`.
* `p1so_ghost_special`: by the stability condition such a component has at least three special
  points (`S²` is simply connected, and the area of a constant map is zero).
* `P1soData`, `p1so_data`: the main component, parametrized by the inverse of the map, and the
  ghosts.
* `P1soData.smooth`, `P1soData.shN`, `P1soData.shT`, `P1soData.shC`: for each shape of the domain
  the isomorphism onto the model domain, along which the map is the model map.
* **`p1so_nf`**: a solution of the class `[ℙ¹]` with three marked points, arithmetic genus zero and
  ghosts biholomorphic to `(S², jStd)` is in one of the normal forms `P1ClsNF`, `P1ClsDNF`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Points and automorphisms of `S²` -/

/-- Triples of distinct points as points of `Conf₃(S²)`. -/
lemma p1so_conf {q : Fin 3 → S2} (hq : Injective q) : ∃ p : p1Conf3, ∀ i, p1Pt p i = q i := by
  refine ⟨⟨(q 0, q 1, q 2), fun h => ?_, fun h => ?_, fun h => ?_⟩, fun i => ?_⟩
  · exact absurd (hq h) (by decide)
  · exact absurd (hq h) (by decide)
  · exact absurd (hq h) (by decide)
  · fin_cases i <;> rfl

lemma p1so_inj3 {W : Type*} {a b c : W} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- A point different from two given ones. -/
lemma p1so_third (a b : S2) : ∃ r : S2, r ≠ a ∧ r ≠ b := by
  by_contra h
  push Not at h
  have h01 : pt 0 ≠ pt 1 := fun e => absurd (pt_injective e) (by decide)
  have h02 : pt 0 ≠ pt 2 := fun e => absurd (pt_injective e) (by decide)
  have h12 : pt 1 ≠ pt 2 := fun e => absurd (pt_injective e) (by decide)
  by_cases h0 : pt 0 = a
  · have h1 := h (pt 1) fun e => h01 (h0.trans e.symm)
    have h2 := h (pt 2) fun e => h02 (h0.trans e.symm)
    exact h12 (h1.trans h2.symm)
  · by_cases h1 : pt 1 = a
    · exact h02 ((h _ h0).trans (h (pt 2) fun e => h12 (h1.trans e.symm)).symm)
    · exact h01 ((h _ h0).trans (h _ h1).symm)

/-- `c ∈ Conf₃(S²)` with given `c₀ ≠ c₂`. -/
lemma p1so_conf02 {a b : S2} (h : a ≠ b) : ∃ c : p1Conf3, p1Pt c 0 = a ∧ p1Pt c 2 = b := by
  obtain ⟨r, h1, h2⟩ := p1so_third a b
  obtain ⟨c, hc⟩ := p1so_conf (p1so_inj3 (Ne.symm h1) h h2)
  exact ⟨c, hc 0, hc 2⟩

/-- **An automorphism of `S²` with given values at `e₀, −e₂, e₂`.** -/
lemma p1so_aut_neg {q : Fin 3 → S2} (hq : Injective q) :
    ∃ A : HolAutS2, A.φ (pt 0) = q 0 ∧ A.φ (-pt 2) = q 1 ∧ A.φ (pt 2) = q 2 := by
  obtain ⟨p, hp⟩ := p1so_conf hq
  obtain ⟨w, hw⟩ := p1so_conf (q := ![pt 0, -pt 2, pt 2]) (p1so_inj3 (pt_ne_neg 0)
    (fun e => absurd (pt_injective e) (by decide)) (fun e => pt_ne_neg 2 e.symm))
  have key : ∀ i, (p1MAutComp (p1MobAut w).symm (p1MobAut p)).φ (p1Pt w i) = q i := fun i => by
    change p1Mob p (p1MobInv w (p1Pt w i)) = q i
    rw [p1MobInv_eval, p1Mob_eval, hp]
  refine ⟨p1MAutComp (p1MobAut w).symm (p1MobAut p), ?_, ?_, ?_⟩
  · rw [← key 0, hw]; rfl
  · rw [← key 1, hw]; rfl
  · rw [← key 2, hw]; rfl

/-! ## 2. The condition on the ghosts -/

section Main

variable {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ}

/-- **The ghost components are standard spheres**: every component of the domain on which the map
is constant has a biholomorphic parametrization by `(S², jStd)`. -/
def P1soGhost (α : StableMap omS2 3 k δ) : Prop :=
  ∀ x, (∀ y ∈ connectedComponent x, α.u y = α.u x) → ∃ g, P1soPar α.dom x g

/-- A component parametrized by the sphere is simply connected. -/
lemma P1soPar.simplyConnected {m : ℕ} {X : NodalSurface m} {x : X.S} {g : S2 → X.S}
    (h : P1soPar X x g) : SimplyConnectedSpace (connectedComponent x) := by
  have := p1so_simplyConnected
  have he : Topology.IsEmbedding g :=
    (h.smooth.continuous.isClosedEmbedding h.inj).isEmbedding
  have e : S2 ≃ₜ connectedComponent x := he.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- **A ghost which is a standard sphere has at least three special points.** -/
theorem p1so_ghost_special (x : α.dom.S) (hc : ∀ y ∈ connectedComponent x, α.u y = α.u x)
    {g : S2 → α.dom.S} (h : P1soPar α.dom x g) : 3 ≤ p1soSp α.dom (p1soK α.dom x) := by
  by_contra hlt
  have h1 : α.dom.IsUnstableComponent x := Or.inl ⟨h.simplyConnected, by
    have e : α.dom.special ∩ connectedComponent x =
        α.dom.special ∩ {y | p1soK α.dom y = p1soK α.dom x} := by
      ext y
      simp only [mem_inter_iff, and_congr_right_iff]
      exact fun _ => p1soK_eq.symm
    rw [e]
    change p1soSp α.dom (p1soK α.dom x) ≤ 2
    omega⟩
  have h2 := α.stable x h1
  rw [p1so_area_const x hc] at h2
  exact lt_irrefl _ h2

/-! ## 3. The isomorphisms onto the model domains -/

/-- The data of a solution: the main component with its parametrization, and the ghosts. -/
structure P1soData (α : StableMap omS2 3 k δ) (x₀ : α.dom.S) (g₀ : S2 → α.dom.S) : Prop where
  par : P1soPar α.dom x₀ g₀
  inv : ∀ q, α.u (g₀ q) = q
  ghost : ∀ x, p1soK α.dom x ≠ p1soK α.dom x₀ →
    (∀ y, p1soK α.dom y = p1soK α.dom x → α.u y = α.u x) ∧ ∃ g, P1soPar α.dom x g

/-- A solution of the class `[ℙ¹]` with standard ghosts has such data. -/
theorem p1so_data (hk : 3 ≤ k) (hh : α.IsHolomorphic jStd) (hcl : P1soClass α.dom α.u)
    (hG : P1soGhost α) : ∃ x₀ g₀, P1soData α x₀ g₀ := by
  obtain ⟨x₀, g₀, h1, h2, h3⟩ := p1so_degree_one (p1so_hol_of_solution hk α hh) hcl
  refine ⟨x₀, g₀, h1, h2, fun x hx => ?_⟩
  have hc := h3 x fun h => hx (p1soK_eq'.2 h)
  exact ⟨fun y hy => hc y (p1soK_eq.1 hy), hG x hc⟩

namespace P1soData

variable {x₀ : α.dom.S} {g₀ : S2 → α.dom.S} (H : P1soData α x₀ g₀)

include H

lemma g₀_u {y : α.dom.S} (hy : p1soK α.dom y = p1soK α.dom x₀) : g₀ (α.u y) = y := by
  have h1 := p1soK_eq.1 hy
  rw [← H.par.range_eq] at h1
  obtain ⟨q, rfl⟩ := h1
  rw [H.inv]

lemma u_ne {y z : α.dom.S} (hy : p1soK α.dom y = p1soK α.dom x₀)
    (hz : p1soK α.dom z = p1soK α.dom x₀) (h : y ≠ z) : α.u y ≠ α.u z := fun e =>
  h (by rw [← H.g₀_u hy, e, H.g₀_u hz])

/-- **No node**: the solution is a Möbius map. -/
theorem smooth (h : P1soShS α.dom x₀) : ∃ p, P1ClsSmNF α p := by
  obtain ⟨hn, hc⟩ := h
  obtain ⟨p, hp⟩ := p1so_conf (q := fun i => α.u (α.dom.marked i)) fun i j hij => by
    by_contra hne
    exact H.u_ne (hc _) (hc _) (fun e => hne (α.dom.marked.injective e)) hij
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (k := 0) (fun _ => x₀) (fun _ => g₀ ∘ (p1MobAut p).φ)
    (fun _ => H.par.comp _) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun y => ⟨0, p1soK_eq.1 (hc y)⟩
  have hψ' : ∀ y, ψ (g₀ (p1Mob p y)) = y := fun y => hψ 0 y
  let f : α.dom.Iso sphere3 :=
    { φ := ψ
      holo := hψh
      marked := fun i => by
        have h1 : g₀ (p1Mob p (pt i)) = α.dom.marked i := by
          rw [p1Mob_eval, hp, H.g₀_u (hc _)]
        exact (congrArg ψ h1.symm).trans (hψ' (pt i))
      nodes := by rw [hn, image_empty]; rfl }
  refine ⟨p, f, fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, g₀ (p1Mob p y) = x :=
    ⟨p1MobInv p (α.u x), by rw [p1Mob_p1MobInv, H.g₀_u (hc _)]⟩
  exact (congrArg (p1Mob p) (hψ' y)).trans (H.inv _).symm

/-- The common data of the shapes with one node: two spheres with prescribed parametrizations. -/
lemma two {a b : α.dom.S} (hn : α.dom.nodes = {s(a, b)}) (ha : p1soK α.dom a = p1soK α.dom x₀)
    (hb : p1soK α.dom b ≠ p1soK α.dom x₀)
    (hc : ∀ y, p1soK α.dom y = p1soK α.dom x₀ ∨ p1soK α.dom y = p1soK α.dom b)
    {g₁ : S2 → α.dom.S} (hg₁ : P1soPar α.dom b g₁) (c : p1Conf3) (hc2 : p1Pt c 2 = α.u a)
    (A : HolAutS2) (hA : g₁ (A.φ (pt 2)) = b) :
    ∃ ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S S22 ∞,
      (∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y : E2 →L[ℝ] E2).comp (α.dom.j.J y) =
        ((jStd.sum jStd).J (ψ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y)) ∧
      Sym2.map ψ '' α.dom.nodes = twoSpheres.nodes ∧
      (∀ z, ψ (g₀ (p1Mob c z)) = Sum.inl z) ∧ (∀ z, ψ (g₁ (A.φ z)) = Sum.inr z) ∧
      ∀ x, p1NCentreU c (ψ x) = α.u x := by
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (X := α.dom) (k := 1) ![x₀, b]
    ![g₀ ∘ (p1MobAut c).φ, g₁ ∘ A.φ]
    (fun v => by
      fin_cases v
      · exact H.par.comp _
      · exact hg₁.comp _)
    (fun v w h => by
      fin_cases v <;> fin_cases w
      · rfl
      · exact absurd (p1soK_eq'.2 h).symm hb
      · exact absurd (p1soK_eq'.2 h) hb
      · rfl)
    (fun y => by
      rcases hc y with h | h
      · exact ⟨0, p1soK_eq.1 h⟩
      · exact ⟨1, p1soK_eq.1 h⟩)
  have h0 : ∀ z, ψ (g₀ (p1Mob c z)) = (Sum.inl z : S22) := fun z => hψ 0 z
  have h1 : ∀ z, ψ (g₁ (A.φ z)) = (Sum.inr z : S22) := fun z => hψ 1 z
  have ha' : g₀ (p1Mob c (pt 2)) = a := by rw [p1Mob_eval, hc2, H.g₀_u ha]
  refine ⟨ψ, hψh, ?_, h0, h1, fun x => ?_⟩
  · have ea : ψ a = (Sum.inl (pt 2) : S22) := (congrArg ψ ha'.symm).trans (h0 _)
    have eb : ψ b = (Sum.inr (pt 2) : S22) := (congrArg ψ hA.symm).trans (h1 _)
    rw [hn, image_singleton, Sym2.map_mk]
    exact congrArg₂ (fun x y : S22 => ({s(x, y)} : Set (Sym2 S22))) ea eb
  · rcases hc x with h | h
    · obtain ⟨y, rfl⟩ : ∃ y, g₀ (p1Mob c y) = x :=
        ⟨p1MobInv c (α.u x), by rw [p1Mob_p1MobInv, H.g₀_u h]⟩
      exact (congrArg (p1NCentreU c) (h0 y)).trans (H.inv _).symm
    · have h3 := p1soK_eq.1 h
      rw [← hg₁.range_eq] at h3
      obtain ⟨w, rfl⟩ := h3
      have h4 := h1 (A.ψ w)
      rw [A.right] at h4
      refine (congrArg (p1NCentreU c) h4).trans ?_
      rw [p1NCentreU_inr, hc2, (H.ghost b hb).1 _ h]
      exact α.matching a b (by rw [hn]; rfl)

/-- **One node, two marked points on the ghost.** -/
theorem shN {i : Fin 3} {a b : α.dom.S} (h : P1soShN α.dom x₀ i a b) : ∃ s c, P1ClsNNF α s c := by
  obtain ⟨hn, ha, hb, hc, hi, hj⟩ := h
  have hab : s(a, b) ∈ α.dom.nodes := by rw [hn]; rfl
  obtain ⟨-, g₁, hg₁⟩ := H.ghost b hb
  have hcov : ∀ y, p1soK α.dom y = p1soK α.dom b → ∃ r, g₁ r = y := fun y hy => by
    have := p1soK_eq.1 hy
    rwa [← hg₁.range_eq] at this
  obtain ⟨c, hc0, hc2⟩ := p1so_conf02 (H.u_ne hi ha fun e =>
    α.dom.marked_not_nodal i _ hab (by rw [e]; exact Sym2.mem_mk_left _ _))
  -- the stratum
  obtain ⟨s, hs⟩ : ∃ s, p1NMain s = i := by fin_cases i; exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  have hg0 : p1NGhost s 0 ≠ i := by rw [← hs]; fin_cases s <;> decide
  have hg1 : p1NGhost s 1 ≠ i := by rw [← hs]; fin_cases s <;> decide
  have hg01 : p1NGhost s 0 ≠ p1NGhost s 1 := by fin_cases s <;> decide
  obtain ⟨r0, hr0⟩ := hcov _ (hj _ hg0)
  obtain ⟨r1, hr1⟩ := hcov _ (hj _ hg1)
  obtain ⟨rb, hrb⟩ := hcov b rfl
  have hmb : ∀ j, α.dom.marked j ≠ b := fun j e =>
    α.dom.marked_not_nodal j _ hab (by rw [e]; exact Sym2.mem_mk_right _ _)
  obtain ⟨q, hq⟩ := p1so_conf (q := ![r0, r1, rb]) (p1so_inj3
    (fun e => hg01 (α.dom.marked.injective (by rw [← hr0, ← hr1, e])))
    (fun e => hmb _ (by rw [← hr0, e, hrb])) (fun e => hmb _ (by rw [← hr1, e, hrb])))
  have hA : ∀ i, (p1MobAut q).φ (pt i) = ![r0, r1, rb] i := fun i => (p1Mob_eval q i).trans (hq i)
  obtain ⟨ψ, hψh, hψn, h0, h1, hu⟩ := H.two hn ha hb hc hg₁ c hc2 (p1MobAut q)
    (by rw [hA]; exact hrb)
  have hm0 : ψ (α.dom.marked i) = Sum.inl (pt 0) := by
    rw [← h0, p1Mob_eval, hc0, H.g₀_u hi]
  have hm1 : ψ (α.dom.marked (p1NGhost s 0)) = Sum.inr (pt 0) := by
    rw [← h1, hA]; exact congrArg ψ hr0.symm
  have hm2 : ψ (α.dom.marked (p1NGhost s 1)) = Sum.inr (pt 1) := by
    rw [← h1, hA]; exact congrArg ψ hr1.symm
  let f : α.dom.Iso (p1NDom0 s) :=
    { φ := ψ
      holo := hψh
      marked := fun l => by
        subst hs
        change ψ (α.dom.marked l) = markedTwo (p1NLab s l)
        fin_cases s <;> fin_cases l <;> first | exact hm0 | exact hm1 | exact hm2
      nodes := hψn }
  exact ⟨s, c, f, hu⟩

/-- **One node, three marked points on the ghost.** -/
theorem shT {a b : α.dom.S} (h : P1soShT α.dom x₀ a b) : ∃ l κ h c, P1ClsTNF α l κ h c := by
  obtain ⟨hn, ha, hb, hc, hj⟩ := h
  have hab : s(a, b) ∈ α.dom.nodes := by rw [hn]; rfl
  obtain ⟨-, g₁, hg₁⟩ := H.ghost b hb
  have hcov : ∀ y, p1soK α.dom y = p1soK α.dom b → ∃ r, g₁ r = y := fun y hy => by
    have := p1soK_eq.1 hy
    rwa [← hg₁.range_eq] at this
  obtain ⟨c, hc2⟩ : ∃ c : p1Conf3, p1Pt c 2 = α.u a := p1cls_exists_conf (α.u a)
  choose r hr using fun j => hcov _ (hj j)
  obtain ⟨rb, hrb⟩ := hcov b rfl
  have hmb : ∀ j, α.dom.marked j ≠ b := fun j e =>
    α.dom.marked_not_nodal j _ hab (by rw [e]; exact Sym2.mem_mk_right _ _)
  have hrr : ∀ i j, i ≠ j → r i ≠ r j := fun i j hij e =>
    hij (α.dom.marked.injective (by rw [← hr, ← hr, e]))
  have hrrb : ∀ i, r i ≠ rb := fun i e => hmb i (by rw [← hr, e, hrb])
  obtain ⟨A, hA0, hA1, hA2⟩ := p1so_aut_neg (q := ![r 0, r 1, rb])
    (p1so_inj3 (hrr 0 1 (by decide)) (hrrb 0) (hrrb 1))
  -- the fourth point
  set z := A.ψ (r 2) with hz
  have hAz : A.φ z = r 2 := A.right _
  have hzn : z ≠ -pt 2 := fun e => hrr 2 1 (by decide) (by rw [← hAz, e, hA1]; rfl)
  have hz2 : z ≠ pt 2 := fun e => hrrb 2 (by rw [← hAz, e, hA2]; rfl)
  have hz0 : z ≠ pt 0 := fun e => hrr 2 0 (by decide) (by rw [← hAz, e, hA0]; rfl)
  set κ := nodeU_chart z with hκ
  have hzκ : nodeU_chart.symm κ = z := nodeSa_chi_symm_chi hzn
  have hκ0 : κ ≠ 0 := fun e => hz2 (by rw [← hzκ, e, nodeSa_chi_symm_zero])
  have hκ1 : κ ≠ 1 := fun e => hz0 (by rw [← hzκ, e, nodeSa_chi_symm_one])
  have hκp : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  -- the scale
  set t : ℝ := 1 + ‖κ‖⁻¹ with ht
  have htp : 0 < t := by positivity
  have hln : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp]
  have hexp : Real.exp (-2 * Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hl0 : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
  have hL : P1TripLam (t : ℂ) κ := by
    refine ⟨hκ0, hκ1, ?_, ?_⟩
    · rw [hln]; have : 0 < ‖κ‖⁻¹ := by positivity
      linarith
    · rw [norm_mul, hln, ht, add_mul, one_mul, inv_mul_cancel₀ hκp.ne']; linarith
  set B := p1MAutComp (p1propScAut (t : ℂ)⁻¹ (inv_ne_zero hl0)) A with hB
  have hBφ : ∀ y, B.φ y = A.φ (sdlJ_scale (t : ℂ)⁻¹ (inv_ne_zero hl0) y) := fun y => rfl
  have hBχ : ∀ w, B.φ (nodeU_chart.symm w) = A.φ (nodeU_chart.symm ((t : ℂ)⁻¹ * w)) := fun w => by
    rw [hBφ, sdlJ_scale_chi]
  have hB2 : B.φ (pt 2) = rb := by
    rw [← nodeSa_chi_symm_zero, hBχ, mul_zero, nodeSa_chi_symm_zero, hA2]; rfl
  obtain ⟨ψ, hψh, hψn, h0, h1, hu⟩ := H.two hn ha hb hc hg₁ c hc2 B (by rw [hB2]; exact hrb)
  have hm0 : ψ (α.dom.marked 0) = Sum.inr (nodeU_chart.symm (t : ℂ)) := by
    rw [← h1, hBχ, inv_mul_cancel₀ hl0, nodeSa_chi_symm_one, hA0]; exact congrArg ψ (hr 0).symm
  have hm1 : ψ (α.dom.marked 1) = Sum.inr (-pt 2) := by
    rw [← h1, hBφ, p1iny_scale_neg, hA1]; exact congrArg ψ (hr 1).symm
  have hm2 : ψ (α.dom.marked 2) = Sum.inr (nodeU_chart.symm ((t : ℂ) * κ)) := by
    rw [← h1, hBχ, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul, hzκ, hAz]
    exact congrArg ψ (hr 2).symm
  let f : α.dom.Iso (p1TripDom0F (t : ℂ) κ hL) :=
    { φ := ψ
      holo := hψh
      marked := fun l => by
        fin_cases l
        exacts [hm0, hm1, hm2]
      nodes := hψn }
  exact ⟨_, _, hL, c, f, hu⟩

/-- **Two nodes: a chain.** -/
theorem shC {i : Fin 3} {a b c d : α.dom.S} (h : P1soShC α.dom x₀ i a b c d) :
    ∃ m c, P1ClsCNF α m c := by
  obtain ⟨hn, ha, hb, hd, hdb, hcb, hbc, hcv, hi, hj⟩ := h
  have hab : s(a, b) ∈ α.dom.nodes := by rw [hn]; exact Or.inl rfl
  have hcd : s(c, d) ∈ α.dom.nodes := by rw [hn]; exact Or.inr rfl
  obtain ⟨hub, g₁, hg₁⟩ := H.ghost b hb
  obtain ⟨hud, g₂, hg₂⟩ := H.ghost d hd
  have hcov₁ : ∀ y, p1soK α.dom y = p1soK α.dom b → ∃ r, g₁ r = y := fun y hy => by
    have := p1soK_eq.1 hy
    rwa [← hg₁.range_eq] at this
  have hcov₂ : ∀ y, p1soK α.dom y = p1soK α.dom d → ∃ r, g₂ r = y := fun y hy => by
    have := p1soK_eq.1 hy
    rwa [← hg₂.range_eq] at this
  obtain ⟨e, he2⟩ : ∃ e : p1Conf3, p1Pt e 2 = α.u a := p1cls_exists_conf (α.u a)
  have hvb : α.u b = α.u a := (α.matching a b hab).symm
  have hvd : α.u d = α.u a := by
    rw [← α.matching c d hcd, hub c hcb, hvb]
  -- the middle ghost
  obtain ⟨ri, hri⟩ := hcov₁ _ hi
  obtain ⟨rc, hrc⟩ := hcov₁ _ hcb
  obtain ⟨rb, hrb⟩ := hcov₁ b rfl
  obtain ⟨A, hA0, hA1, hA2⟩ := p1so_aut_neg (q := ![ri, rc, rb]) (p1so_inj3
    (fun h => α.dom.marked_not_nodal i _ hcd (by rw [← hri, h, hrc]; exact Sym2.mem_mk_left _ _))
    (fun h => α.dom.marked_not_nodal i _ hab (by rw [← hri, h, hrb]; exact Sym2.mem_mk_right _ _))
    (fun h => hbc (by rw [← hrb, ← hrc, h])))
  -- the end ghost
  set τ := p1cdTau i with hτ
  have hτi : τ i = 2 := p1cdTau_self i
  have hne : ∀ j : Fin 3, j ≠ 2 → τ.symm j ≠ i := fun j hj h => hj (by
    rw [← hτi, ← h, Equiv.apply_symm_apply])
  obtain ⟨r0, hr0⟩ := hcov₂ _ (hj _ (hne 0 (by decide)))
  obtain ⟨r1, hr1⟩ := hcov₂ _ (hj _ (hne 1 (by decide)))
  obtain ⟨rd, hrd⟩ := hcov₂ d rfl
  have hmd : ∀ j, α.dom.marked j ≠ d := fun j e =>
    α.dom.marked_not_nodal j _ hcd (by rw [e]; exact Sym2.mem_mk_right _ _)
  obtain ⟨q, hq⟩ := p1so_conf (q := ![r0, r1, rd]) (p1so_inj3
    (fun e => absurd (τ.symm.injective (α.dom.marked.injective (by rw [← hr0, ← hr1, e])))
      (by decide : (0 : Fin 3) ≠ 1))
    (fun e => hmd _ (by rw [← hr0, e, hrd])) (fun e => hmd _ (by rw [← hr1, e, hrd])))
  have hB : ∀ i, (p1MobAut q).φ (pt i) = ![r0, r1, rd] i := fun i => (p1Mob_eval q i).trans (hq i)
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (X := α.dom) (k := 2) ![x₀, b, d]
    ![g₀ ∘ (p1MobAut e).φ, g₁ ∘ A.φ, g₂ ∘ (p1MobAut q).φ]
    (fun v => by
      fin_cases v
      · exact H.par.comp _
      · exact hg₁.comp _
      · exact hg₂.comp _)
    (fun v w h => by
      have h := p1soK_eq'.2 h
      fin_cases v <;> fin_cases w
      · rfl
      · exact absurd h.symm hb
      · exact absurd h.symm hd
      · exact absurd h hb
      · rfl
      · exact absurd h.symm hdb
      · exact absurd h hd
      · exact absurd h hdb
      · rfl)
    (fun y => by
      rcases hcv y with h | h | h
      · exact ⟨0, p1soK_eq.1 h⟩
      · exact ⟨1, p1soK_eq.1 h⟩
      · exact ⟨2, p1soK_eq.1 h⟩)
  have h0 : ∀ z, ψ (g₀ (p1Mob e z)) = NTSph.comp 2 0 z := fun z => hψ 0 z
  have h1 : ∀ z, ψ (g₁ (A.φ z)) = NTSph.comp 2 1 z := fun z => hψ 1 z
  have h2 : ∀ z, ψ (g₂ ((p1MobAut q).φ z)) = NTSph.comp 2 2 z := fun z => hψ 2 z
  have ea : ψ a = NTSph.comp 2 0 (pt 2) := by rw [← h0, p1Mob_eval, he2, H.g₀_u ha]
  have eb : ψ b = NTSph.comp 2 1 (pt 2) := by rw [← h1, hA2]; exact congrArg ψ hrb.symm
  have ec : ψ c = NTSph.comp 2 1 (-pt 2) := by rw [← h1, hA1]; exact congrArg ψ hrc.symm
  have ed : ψ d = NTSph.comp 2 2 (pt 2) := by rw [← h2, hB]; exact congrArg ψ hrd.symm
  have em : ∀ j, ψ (α.dom.marked (τ.symm j)) = chain3.X.marked (chain3Lab j) := fun j => by
    fin_cases j
    · change ψ (α.dom.marked (τ.symm 0)) = NTSph.comp 2 2 (pt 0)
      rw [← h2, hB]; exact congrArg ψ hr0.symm
    · change ψ (α.dom.marked (τ.symm 1)) = NTSph.comp 2 2 (pt 1)
      rw [← h2, hB]; exact congrArg ψ hr1.symm
    · change ψ (α.dom.marked (τ.symm 2)) = NTSph.comp 2 1 (pt 0)
      rw [← hτi, Equiv.symm_apply_apply, ← h1, hA0]; exact congrArg ψ hri.symm
  let f : α.dom.Iso (chain3Dom τ) :=
    { φ := ψ
      holo := hψh
      marked := fun l => by
        have := em (τ l)
        rwa [Equiv.symm_apply_apply] at this
      nodes := by
        change _ = chain3.X.nodes
        rw [chain3_nodes, hn, image_pair, Sym2.map_mk, Sym2.map_mk]
        exact congrArg₂ (fun x y : Sym2 (NTSph 2) => ({x, y} : Set (Sym2 (NTSph 2))))
          (congrArg₂ (fun x y : NTSph 2 => s(x, y)) ea eb)
          (congrArg₂ (fun x y : NTSph 2 => s(x, y)) ec ed) }
  refine ⟨i, e, f, fun x => ?_⟩
  change p1Mob e (ntCentre3.fold (ψ x)) = α.u x
  rcases hcv x with h | h | h
  · obtain ⟨y, rfl⟩ : ∃ y, g₀ (p1Mob e y) = x :=
      ⟨p1MobInv e (α.u x), by rw [p1Mob_p1MobInv, H.g₀_u h]⟩
    rw [h0, H.inv]
    exact congrArg (p1Mob e) ((ntCentre3.fold_comp_apply 0 y).trans
      (congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) y))
  · obtain ⟨w, rfl⟩ := hcov₁ x h
    have h4 := h1 (A.ψ w)
    rw [A.right] at h4
    rw [h4, hub _ h, hvb, ← he2, ← p1Mob_eval e 2]
    exact congrArg (p1Mob e) (ntCentre3.fold_ghost
      (p1cls_notMem_main (by decide : (1 : Fin 3) ≠ 0)) _)
  · obtain ⟨w, rfl⟩ := hcov₂ x h
    have h4 := h2 ((p1MobAut q).ψ w)
    rw [(p1MobAut q).right] at h4
    rw [h4, hud _ h, hvd, ← he2, ← p1Mob_eval e 2]
    exact congrArg (p1Mob e) (ntCentre3.fold_ghost
      (p1cls_notMem_main (by decide : (2 : Fin 3) ≠ 0)) _)

end P1soData

/-! ## 4. The solutions are in normal form -/

/-- **The solutions of the class `[ℙ¹]` with standard ghosts are in normal form.**  Let `α` be a
stable map into `S²` with three marked points and arithmetic genus zero, with `∂̄ u = 0`, of the
class `[ℙ¹]`, whose ghost components are standard spheres.  Then `α` is in one of the normal forms
of the smooth stratum, of a ghost with two or three marked points, or of the chains. -/
theorem p1so_nf (hk : 3 ≤ k) (hh : α.IsHolomorphic jStd) (hg : α.dom.arithGenus = 0)
    (hcl : P1soClass α.dom α.u) (hG : P1soGhost α) : P1ClsNF α ∨ P1ClsDNF α := by
  obtain ⟨x₀, g₀, H⟩ := p1so_data hk hh hcl hG
  have hst : ∀ C, C ≠ p1soK α.dom x₀ → 3 ≤ p1soSp α.dom C := fun C hC => by
    rw [← p1soK_out C] at hC ⊢
    obtain ⟨h1, g, hg⟩ := H.ghost _ hC
    exact p1so_ghost_special _ (fun y hy => h1 y (p1soK_eq.2 hy)) hg
  rcases p1so_shape α.dom x₀ hg hst with h | ⟨i, a, b, h⟩ | ⟨a, b, h⟩ | ⟨i, a, b, c, d, h⟩
  · exact Or.inl (Or.inl (H.smooth h))
  · exact Or.inl (Or.inr (H.shN h))
  · exact Or.inr (Or.inl (H.shT h))
  · exact Or.inr (Or.inr (H.shC h))

end Main

end GWMemoir

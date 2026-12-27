import SFT.Building.IndexOrbitReverse

/-!
# The index on the decaying sections, in terms of the indices of the periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Proposition 1.7.1.

* `OrbitData W J a u`: at every puncture `x` of the map `(a, u)` a sign `ε_x = ±1`, a periodic orbit `P_x`, and special coordinates `ψ_x` along `P_x`, that is a unitary trivialization of the contact
  planes over `P_x`; `OrbitData.exists_of_ends`: they exist for every map with ends at periodic orbits.
* `OrbitData.frames`: the frames `ℂ ⊕ ψ_x` at the punctures; `loop_frames`: the loops of the operator are `0 ⊕ S_x`, reversed at the negative punctures.
* `OrbitData.mu`: the index `μ^{ψ_x}(P_x)`; `czE_frames`: the contribution of the puncture is `ε_x μ(P_x) - 1`.
* **`index_orbits`**: on the decaying sections `ind = 2n (1 + #N - g_a - #W.D) - (n + 1) #Γ + Σ_x ε_x μ(P_x) + 2 c₁`, with `c₁` relative to the trivializations `ψ_x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap IsSymm IsLoopSmooth SumV sumCS SmLoop sumSmLoop)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-! ## 1. The asymptotic form with the loop -/

/-- **The asymptotic form at a cylindrical end**, as `CylEndAt.asymForm`, with the statement about the loop. -/
theorem CylEndAt.exists_asymForm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
    (h : W.IsSmoothCylMap J.Jtilde a u) (h1 : CylEndAt W J.Jtilde a u x φ A c q) (S : SmLoop V)
    (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), μ ∉ Ioo (-W.w m x) 0) {G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)} {L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V}
    (F : LoopFrame 𝒜 J₀ S.1 (fun t => Φ (q t)) G L) : ∃ Ψ : (mapBundle 𝒜 h).AsymForm V (mapTerm 𝒜 a u) x, Ψ.J₀ = J₀ ∧ Ψ.S = S.1 := by
  have hu := (h.eventually x).2
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hl).2
  have ha := h1.lim_term 𝒜 (h.eventually x).1 hu
  have hP := (h1.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ (q t)) hl h1.per_loop 𝒜.contDiff_aP
  have hK := (h1.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ (q t)) hl h1.per_loop 𝒜.contDiff_aK
  have eP : ∀ t, 𝒜.aP (Φ (q t)) = G t ∘L L t := fun t => ContinuousLinearMap.ext fun w => (F.proj t w).symm
  have eK : ∀ t, 𝒜.aK (Φ (q t)) = G t ∘L (J₀.J ∘L L t) := fun t => ContinuousLinearMap.ext fun w => by
    rw [Ambient.aK, ContinuousLinearMap.comp_apply, eP]; exact F.complex t _
  exact ⟨{
    φ := φ
    hφ := h1.hol
    J₀ := J₀
    S := S.1
    symm := S.2.1
    smooth_S := S.2.2
    gap := gap
    G := G
    L := L
    a := fun t => 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t))
    smooth_G := F.smooth_G
    smooth_L := F.smooth_L
    smooth_a := 𝒜.contDiff_zB.comp (f := fun t => (Φ (q t), (((A, 0) : ℝ × (ι → ℝ)), ((0 : ℝ), deriv (fun t => Φ (q t)) t))))
      (hl.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hl')))
    per_G := F.per_G
    per_L := F.per_L
    per_a := fun t => by
      have e1 := h1.per_loop (Φ := Φ) t
      have e2 := h1.per_deriv (Φ := Φ) t
      rw [e1, e2]
    inv := F.inv
    lim_P := fun k m => (hP.cls k m).congr (s₁ := 0) fun p _ => by rw [mapBundle_P, eP]
    lim_K := fun k m => (hK.cls k m).congr (s₁ := 0) fun p _ => by rw [mapBundle_K, eK]
    lim_A := ha.cls
    eq_S := fun t v => F.eq_zB h1 t v }, rfl, rfl⟩

/-! ## 2. The data at the punctures -/

variable (W J a u) in
/-- **The ends of the map**: at every puncture the sign, the periodic orbit and a unitary trivialization of the contact planes over the orbit, by special coordinates. -/
structure OrbitData where
  φ : W.Γ → OpenPartialHomeomorph X.S ℂ
  ε : W.Γ → ℝ
  c : W.Γ → ℝ
  P : W.Γ → PeriodicOrbit E Q
  γ : W.Γ → EmbeddedLoop E Q
  end_ : ∀ x, OrbitEndAt W J a u x.1 (φ x) (ε x) (c x) (P x) (γ x)
  ψ : ∀ _ : W.Γ, SpecialCoord J (stdCS (n - 1))
  hψ : ∀ x, (ψ x).loop = (γ x).1

namespace OrbitData

/-- They exist for a map with ends at periodic orbits. -/
theorem exists_of_ends (ho : HasOrbitEnds W J a u) : Nonempty (OrbitData W J a u) := by
  choose φ ε c P γ h using fun x : W.Γ => ho x.1 x.2
  choose ψ hψ using fun x => lemma_18_13_std (J := J) (h x).reeb (γ x) (h x).mem
  exact ⟨⟨φ, ε, c, P, γ, h, ψ, hψ⟩⟩

variable (𝒪 : OrbitData W J a u)

lemma isFor (x : W.Γ) : (𝒪.ψ x).IsFor (𝒪.P x) := ⟨𝒪.γ x, (𝒪.end_ x).mem, 𝒪.hψ x⟩

lemma nondeg (x : W.Γ) : (𝒪.P x).IsNondegenerate H := nondeg_of_admissible (𝒪.end_ x).reeb (𝒪.isFor x) ((𝒪.end_ x).adm 0) (W.w_pos 0 x.1)

/-- **The index of the orbit at `x`** in the trivialization `ψ_x`. -/
def mu (x : W.Γ) : ℤ := orbitIndex (𝒪.end_ x).reeb (𝒪.isFor x) (𝒪.nondeg x)

/-- The loop `S_x` on the contact plane. -/
def orb (x : W.Γ) : SmLoop (GWMemoir.StdE (n - 1)) := orbS (𝒪.end_ x).reeb (𝒪.isFor x)

open Classical in
/-- The loop of the operator: `0 ⊕ S_x`, reversed at a negative puncture. -/
def loop (x : W.Γ) : SmLoop (SumV (GWMemoir.StdE (n - 1))) := if 𝒪.ε x = 1 then sumSmLoop (𝒪.orb x) else (sumSmLoop (𝒪.orb x)).neg

theorem exists_asymForm (h : W.IsSmoothCylMap J.Jtilde a u) (x : W.Γ) :
    ∃ Ψ : (mapBundle 𝒜 h).AsymForm (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u) x.1, Ψ.J₀ = sumCS (stdCS (n - 1)) ∧ Ψ.S = (𝒪.loop x).1 := by
  have h1 := 𝒪.end_ x
  have hF := 𝒪.isFor x
  have hψ := 𝒪.hψ x
  have hgap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb x)).1), |μ| ≤ W.w m x.1 → μ = 0 := fun m =>
    SFT.Fredholm.spec_sum (W.lt m x.1) (spec_orbS h1.reeb hF (h1.adm m))
  obtain ⟨G, L, F⟩ := exists_orbFrame 𝒜 h1.reeb hF 0
  have h2 := h1.end_
  rcases h1.sign with he | he
  · have hl : 𝒪.loop x = sumSmLoop (𝒪.orb x) := if_pos he
    have e : (fun t : ℝ => Φ ((𝒪.ψ x).loop (((𝒪.P x).k * t + 0 : ℝ) : S¹))) = fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹)) := funext fun t => by rw [hψ, he, add_zero, one_mul]
    rw [e] at F
    rw [hl]
    exact h2.exists_asymForm 𝒜 h (sumSmLoop (𝒪.orb x)) (fun m μ hμ hm => hm.2.ne (hgap m μ hμ (by rw [abs_of_neg hm.2]; linarith [hm.1]))) F
  · have hl : 𝒪.loop x = (sumSmLoop (𝒪.orb x)).neg := if_neg (by rw [he]; norm_num)
    have F' := F.neg
    have e : (fun t : ℝ => Φ ((𝒪.ψ x).loop (((𝒪.P x).k * (-t) + 0 : ℝ) : S¹))) = fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹)) := funext fun t => by
      rw [hψ, he, add_zero, show ((𝒪.P x).k * -t : ℝ) = -1 * (𝒪.P x).k * t by ring]
    rw [e] at F'
    rw [hl]
    refine h2.exists_asymForm 𝒜 h (sumSmLoop (𝒪.orb x)).neg (fun m μ hμ hm => ?_) F'
    exact hm.2.ne (neg_eq_zero.1 (hgap m (-μ) (neg_mem_spec hμ) (by rw [abs_neg, abs_of_neg hm.2]; linarith [hm.1])))

theorem exists_frame (h : W.IsSmoothCylMap J.Jtilde a u) (x : W.Γ) :
    ∃ Θ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u), Θ.x = x.1 ∧ Θ.x ∈ Θ.U ∧ Θ.J₀ = sumCS (stdCS (n - 1)) ∧ Θ.loop = 𝒪.loop x := by
  obtain ⟨Ψ, h1, h2⟩ := 𝒪.exists_asymForm 𝒜 h x
  obtain ⟨Θ, h3, h4, h5, h6⟩ := Ψ.exists_frame (isZeroOrder_mapTerm 𝒜 h) (Or.inl x.2)
  exact ⟨Θ, h3, h4, h5.trans h1, Subtype.ext (h6.trans h2)⟩

/-- **The frames `ℂ ⊕ ψ_x` at the punctures.** -/
def frames (h : W.IsSmoothCylMap J.Jtilde a u) : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u) where
  V _ := SumV (GWMemoir.StdE (n - 1))
  Φ x := (𝒪.exists_frame 𝒜 h x).choose
  at_x x := (𝒪.exists_frame 𝒜 h x).choose_spec.1
  mem x := (𝒪.exists_frame 𝒜 h x).choose_spec.2.1

variable (h : W.IsSmoothCylMap J.Jtilde a u)

lemma J_frames (x : W.Γ) : ((𝒪.frames 𝒜 h).Φ x).J₀ = sumCS (stdCS (n - 1)) := (𝒪.exists_frame 𝒜 h x).choose_spec.2.2.1

lemma loop_frames (x : W.Γ) : ((𝒪.frames 𝒜 h).Φ x).loop = 𝒪.loop x := (𝒪.exists_frame 𝒜 h x).choose_spec.2.2.2

/-- The sign, as an integer. -/
def sgn (x : W.Γ) : ℤ := SignType.sign (𝒪.ε x)

/-- **The contribution of a puncture** is `ε_x μ(P_x) - 1`. -/
theorem czE_frames (x : W.Γ) {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < W.w m x.1) :
    czE ((𝒪.frames 𝒜 h).Φ x).J₀ ((𝒪.frames 𝒜 h).Φ x).loop ε = 𝒪.sgn x * 𝒪.mu x - 1 := by
  have h1 := 𝒪.end_ x
  rw [𝒪.J_frames, 𝒪.loop_frames]
  rcases h1.sign with he | he
  · rw [loop, if_pos he, sgn, he]
    refine (czE_orbit_pos h1.reeb (𝒪.isFor x) (h1.adm m) (W.w_pos m x.1) hε hε'.le (W.lt m x.1)).trans ?_
    rw [sign_one, SignType.coe_one, one_mul]; rfl
  · rw [loop, if_neg (by rw [he]; norm_num), sgn, he]
    refine (czE_orbit_neg h1.reeb (𝒪.isFor x) (h1.adm m) (W.w_pos m x.1) hε hε'.le (W.lt m x.1)).trans ?_
    rw [Left.sign_neg, sign_one, SignType.coe_neg, SignType.coe_one, neg_one_mul]; rfl

/-- **The first Chern number relative to the trivializations `ψ_x`.** -/
def chern [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) : ℤ := EndSystem.EndBundle.mapChern 𝒜 h (𝒪.frames 𝒜 h) hc

open EndSystem.EndBundle in
/-- **The index on the decaying sections.** Every component of the surface contains a puncture. -/
theorem index_orbits [Nonempty X.S] [Fintype W.Γ] (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 h).sp ℓ hℓ)}
    (hD : ∀ m v y, (mapBundle 𝒜 h).ev hℓ m y (D m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n + 1) * W.Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chern 𝒜 h hc := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : W.Γ, ε < W.w (m + 1) x := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : W.Γ, ε < W.w (m + 1) x := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (W.w_pos (m + 1) x))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨h1, h2⟩ := index_mapBundle_of_punctures 𝒜 h (𝒪.frames 𝒜 h) hc m hD hε fun x hx => hε' ⟨x, hx⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.sum_congr rfl fun x _ => 𝒪.czE_frames 𝒜 h x hε (hε' x), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, chern]
  simp only [nsmul_eq_mul, mul_one]
  ring

end OrbitData

end SFT

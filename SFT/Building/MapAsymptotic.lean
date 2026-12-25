import SFT.Building.MapBundle

/-!
# The asymptotic forms and constants of the linearized operator of a map with ends at periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, Definitions 18.19 and 18.21, §6.3 and Lecture 11.1.

`(a, u) : S → ℝ × Q` is a smooth map on a noded surface which is asymptotic to holomorphic cylinders at the punctures (`EndSystem.IsSmoothCylMap`).

* `exists_orbFrame`: a trivialization of the bundle over a periodic orbit in which the limit operator is `∂_s + (i ⊕ J₀) ∂_t + (0 ⊕ S(t))`.
* **`CylEndAt.asymForm`**: such a trivialization gives an asymptotic form of the operator at the end.
* `HasOrbitEnds`: at every puncture the map is asymptotic to `(ε T s + c, γ(ε k t))`, `ε = ±1`, over a periodic orbit for which the weights are admissible.
  **`isAsymptotic_mapBundle`**: then the operator has asymptotic forms at all punctures, for both signs and all covering numbers, and limits at the nodal
  points.
* **`PunctData.fields`**: the asymptotic constants at a puncture: the change `b` of `a` and the shift `λ` along the orbit, as a vector field with the limit
  `(b, λ (Φ ∘ q)'(t))` (`PunctData.asy_field`), which the operator maps to forms which decay (`PunctData.end_field`). `EndFields.pi`, `EndFields.compLin`:
  the constants at several punctures, and linear families of constants.

The theorem for maps and for buildings is in `BuildingLinearized.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap DomBy IsSymm IsLoopSmooth SumV sumCS)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface}
  {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {x y : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}

/-! ## 1. The asymptotic form from a frame over the loop -/

/-- A trivialization `G(t)`, with the inverse `L(t)`, of the bundle over the loop `g(t) = Φ(q(t))`, in which `J̃` is `J₀` and the limit of the operator is
`∂_s + J₀ ∂_t + S(t)`. -/
structure LoopFrame {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J₀ : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (g : ℝ → ι → ℝ)
    (G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)) (L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V) : Prop where
  smooth_G : ContDiff ℝ ∞ G
  smooth_L : ContDiff ℝ ∞ L
  per_G : ∀ t, G (t + 1) = G t
  per_L : ∀ t, L (t + 1) = L t
  inv : ∀ t v, L t (G t v) = v
  proj : ∀ t w, G t (L t w) = 𝒜.aP (g t) w
  complex : ∀ t v, 𝒜.A (g t) (G t v) = G t (J₀.J v)
  eq : ∀ (t : ℝ) v, L t (𝒜.A (g t) (deriv G t v) + 𝒜.dA (g t) (G t v) (0, deriv g t)) = S (t : S¹) v

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- The frame for the loop in the opposite direction. -/
theorem LoopFrame.neg {𝒜 : Ambient J Φ} {g : ℝ → ι → ℝ} {G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)} {L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V} (F : LoopFrame 𝒜 J₀ S g G L) :
    LoopFrame 𝒜 J₀ (negLoop S) (fun t => g (-t)) (fun t => G (-t)) fun t => L (-t) := by
  have per : ∀ {Z : Type} (f : ℝ → Z), (∀ t, f (t + 1) = f t) → ∀ t, f (-(t + 1)) = f (-t) := fun f hf t => by
    rw [← hf (-(t + 1))]; congr 1; ring
  refine ⟨F.smooth_G.comp contDiff_neg, F.smooth_L.comp contDiff_neg, per _ F.per_G, per _ F.per_L, fun t => F.inv (-t), fun t => F.proj (-t),
    fun t => F.complex (-t), fun t v => ?_⟩
  have h1 : deriv (fun t => G (-t)) t = -deriv G (-t) := deriv_comp_neg G t
  have h2 : deriv (fun t => g (-t)) t = -deriv g (-t) := deriv_comp_neg g t
  have h3 := F.eq (-t) v
  have h4 : ((0 : ℝ), -deriv g (-t)) = -((0 : ℝ), deriv g (-t)) := Prod.ext neg_zero.symm rfl
  rw [h1, h2, h4, map_neg, _root_.neg_apply, map_neg, ← neg_add, map_neg, h3]
  change -S ((-t : ℝ) : S¹) v = -S (-(t : S¹)) v
  rw [AddCircle.coe_neg]

/-- The limit of the operator in the frame. -/
theorem LoopFrame.eq_zB {𝒜 : Ambient J Φ} (h1 : CylEndAt W J.Jtilde a u x φ A c q) {G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)} {L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V}
    (F : LoopFrame 𝒜 J₀ S (fun t => Φ (q t)) G L) (t : ℝ) (v : V) :
    J₀.J (L t (deriv G t v)) + (2 : ℝ) • L t (𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)) (G t v)) = S (t : S¹) v := by
  have hl := h1.smooth_loop 𝒜
  have eP : ∀ t, 𝒜.aP (Φ (q t)) = G t ∘L L t := fun t => ContinuousLinearMap.ext fun w => (F.proj t w).symm
  have hT : 𝒜.aP (Φ (q t)) ((A, 0) : ℝ × (ι → ℝ)) = (A, 0) := by
    have h3 := 𝒜.aP_tv (q := q t) A (0 : E)
    rwa [Ambient.tv, map_zero] at h3
  have hPG : ∀ t v, 𝒜.aP (Φ (q t)) (G t v) = G t v := fun t v => by rw [eP, ContinuousLinearMap.comp_apply, F.inv]
  have hLP : ∀ w, L t (𝒜.aP (Φ (q t)) w) = L t w := fun w => by rw [eP, ContinuousLinearMap.comp_apply, F.inv]
  have hJL : ∀ w, J₀.J (L t w) = L t (𝒜.A (Φ (q t)) (𝒜.aP (Φ (q t)) w)) := fun w => by
    rw [eP, ContinuousLinearMap.comp_apply]; exact (((congrArg (L t) (F.complex t (L t w))).trans (F.inv t _))).symm
  -- the derivative of `P G = G`
  have dG : 𝒜.dP (Φ (q t)) (0, deriv (fun t => Φ (q t)) t) (G t v) + 𝒜.aP (Φ (q t)) (deriv G t v) = deriv G t v := by
    have g1 := ((F.smooth_G.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t v))
    rw [map_zero, add_zero] at g1
    have g0 : HasDerivAt (fun t => Φ (q t)) (deriv (fun t => Φ (q t)) t) t := (hl.differentiable (by simp) t).hasDerivAt
    have g2 : HasDerivAt (fun t => 𝒜.aP (Φ (q t))) (fderiv ℝ 𝒜.aP (Φ (q t)) (deriv (fun t => Φ (q t)) t)) t :=
      HasFDerivAt.comp_hasDerivAt (l := 𝒜.aP) (f := fun t => Φ (q t)) t (𝒜.hasFDerivAt_aP (Φ (q t))) g0
    have g3 := g2.clm_apply g1
    rw [show (fun t => 𝒜.aP (Φ (q t)) (G t v)) = fun t => G t v from funext fun t => hPG t v] at g3
    exact g3.unique g1
  have t2 : 𝒜.aP (Φ (q t)) ((0 : ℝ), deriv (fun t => Φ (q t)) t) = ((0 : ℝ), deriv (fun t => Φ (q t)) t) := h1.tan_deriv 𝒜 t
  have t3 : ((A, 0) : ℝ × (ι → ℝ)) + 𝒜.A (Φ (q t)) ((0 : ℝ), deriv (fun t => Φ (q t)) t) = 0 := h1.eq_amb 𝒜 t
  have e1 := Ambient.zB_eq 𝒜 (q := q t) (T := ((A, 0) : ℝ × (ι → ℝ))) (w := ((0 : ℝ), deriv (fun t => Φ (q t)) t)) (h := G t v) hT t2 t3 (hPG t v)
  have e2 := F.eq t v
  rw [e1, map_smul, smul_smul, 𝒜.zA_apply, hLP, hJL, ← e2]
  norm_num
  rw [← map_add, ← map_add, ← add_assoc, ← map_add, add_comm (𝒜.aP (Φ (q t)) _), dG]
  exact map_add _ _ _

/-- **The asymptotic form of the operator at a cylindrical end**, from a frame over the loop and the condition on the eigenvalues. -/
theorem CylEndAt.asymForm (h : W.IsSmoothCylMap J.Jtilde a u) (h1 : CylEndAt W J.Jtilde a u x φ A c q) (symm : IsSymm S) (smooth_S : IsLoopSmooth S)
    (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S), μ ∉ Ioo (-W.w m x) 0) {G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)} {L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V}
    (F : LoopFrame 𝒜 J₀ S (fun t => Φ (q t)) G L) : Nonempty ((mapBundle 𝒜 h).AsymForm V (mapTerm 𝒜 a u) x) := by
  have hu := (h.eventually x).2
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hl).2
  have ha := h1.lim_term 𝒜 (h.eventually x).1 hu
  have hP := (h1.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ (q t)) hl h1.per_loop 𝒜.contDiff_aP
  have hK := (h1.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ (q t)) hl h1.per_loop 𝒜.contDiff_aK
  have eP : ∀ t, 𝒜.aP (Φ (q t)) = G t ∘L L t := fun t => ContinuousLinearMap.ext fun w => (F.proj t w).symm
  have eK : ∀ t, 𝒜.aK (Φ (q t)) = G t ∘L (J₀.J ∘L L t) := fun t => ContinuousLinearMap.ext fun w => by
    rw [Ambient.aK, ContinuousLinearMap.comp_apply, eP]; exact F.complex t _
  refine ⟨{
    φ := φ
    hφ := h1.hol
    J₀ := J₀
    S := S
    symm := symm
    smooth_S := smooth_S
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
    eq_S := fun t v => F.eq_zB h1 t v }⟩

/-! ## 2. The frame over a periodic orbit -/

section Orbit

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₁ : ComplexStr F} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J J₁}

/-- **The frame over the periodic orbit** `t ↦ γ(k t)`, from special coordinates: `(z, w) ↦ (Re z, TΦ((Im z) R + Dψ⁻¹ w))`. -/
theorem exists_orbFrame (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) (θ : ℝ) :
    ∃ G L, LoopFrame 𝒜 (sumCS J₁) (SFT.Fredholm.sumS (SFT.Fredholm.twOrbit hP hψ θ (UnitaryLoop.isSmooth_one (J₀ := J₁))).1)
      (fun t => Φ (ψ.loop ((P.k * t + θ : ℝ) : S¹))) G L := by
  have hlp : ∀ t : ℝ, ψ.loop ((P.k * (t + 1) + θ : ℝ) : S¹) = ψ.loop ((P.k * t + θ : ℝ) : S¹) := fun t => by
    rw [show (P.k * (t + 1) + θ : ℝ) = P.k * t + θ + P.k by ring, AddCircle.coe_add (1 : ℝ) _ (P.k : ℝ)]
    have : ((P.k : ℝ) : S¹) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨P.k, by simp⟩
    rw [this, add_zero]
  let g : ℝ → SumV F →L[ℝ] ℝ × (ι → ℝ) := SFT.Fredholm.orbG 𝒜 ψ P θ
  have hg : ContDiff ℝ ∞ g := SFT.Fredholm.OrbitChart.contDiff_frameT _ θ (UnitaryLoop.isSmooth_one (J₀ := J₁))
  have hgi : ∀ t, Injective (g t) := SFT.Fredholm.OrbitChart.injective_frameT _ θ
  have pg : ∀ t, g (t + 1) = g t := SFT.Fredholm.orbG_per 𝒜 hP hψ θ
  let l : ℝ → ℝ × (ι → ℝ) →L[ℝ] SumV F := fun t => SFT.Fredholm.AsymMap.linv (g t)
  have hl : ContDiff ℝ ∞ l := by
    obtain ⟨U, -, h1, h2, -⟩ := SFT.Fredholm.AsymMap.linv_spec (F := F) (ι := ι)
    exact contDiffOn_univ.1 (h2.comp hg.contDiffOn fun t _ => h1 _ (hgi t))
  have hlg : ∀ t v, l t (g t v) = v := fun t v => SFT.Fredholm.AsymMap.linv_apply (hgi t) v
  let pl : ℝ → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := fun t => 𝒜.aP (Φ (ψ.loop ((P.k * t + θ : ℝ) : S¹)))
  have hgl : ∀ t w, g t (l t (pl t w)) = pl t w := fun t w => by
    obtain ⟨z, hz⟩ := SFT.Fredholm.exists_orbG 𝒜 hP hψ θ t w
    have hz' : g t z = pl t w := hz
    rw [← hz', hlg]
  have hpg : ∀ t v, pl t (g t v) = g t v := fun t v => SFT.Fredholm.AsymMap.proj_frameT 𝒜 hP hψ θ _ t v
  have spl : ContDiff ℝ ∞ pl := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => Φ (ψ.loop ((P.k * t + θ : ℝ) : S¹)) :=
      (𝒜.contDiff_loop ψ).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    exact 𝒜.contDiff_aP.comp h1
  refine ⟨g, fun t => (l t).comp (pl t), hg, hl.clm_comp spl, pg, fun t => ?_, fun t v => ?_, fun t w => hgl t w, fun t v => SFT.Fredholm.orbG_J 𝒜 hP hψ θ t v, fun t v => ?_⟩
  · simp only [l, pl, pg, hlp]
  · change l t (pl t (g t v)) = v
    rw [hpg, hlg]
  · exact SFT.Fredholm.AsymMap.end_eq 𝒜 hP hψ θ (UnitaryLoop.isSmooth_one (J₀ := J₁)) t v

end Orbit

/-! ## 3. Ends at periodic orbits -/

variable (W J a u) in
/-- **At the puncture `x` the map is asymptotic to the cylinder `(ε T s + c, γ(ε k t))` over a periodic orbit `P = ([γ], T, k)`**, with `ε = ±1`, and the weights
of `W` at `x` are admissible for `P`. -/
structure OrbitEndAt (x : X.S) (φ : OpenPartialHomeomorph X.S ℂ) (ε c : ℝ) (P : PeriodicOrbit E Q) (γ : EmbeddedLoop E Q) : Prop where
  sign : IsEndSign ε
  reeb : IsReebOrbit H P
  mem : γ ∈ P.reps
  adm : ∀ m, IsAdmissibleWeight J P (W.w m x)
  end_ : CylEndAt W J.Jtilde a u x φ (ε * P.T) c fun t => γ.1 ((ε * P.k * t : ℝ) : S¹)

variable (W J a u) in
/-- All ends at the punctures are of this kind. -/
def HasOrbitEnds : Prop := ∀ x ∈ W.Γ, ∃ φ ε c P γ, OrbitEndAt W J a u x φ ε c P γ

/-- **The operator has an asymptotic form at an end over a periodic orbit**, for both signs and every covering number. -/
theorem OrbitEndAt.asymForm [T2Space Q] (h : W.IsSmoothCylMap J.Jtilde a u) {ε : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}
    (h1 : OrbitEndAt W J a u x φ ε c P γ) : Nonempty ((mapBundle 𝒜 h).AsymForm (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u) x) := by
  obtain ⟨ψ, hψ⟩ := lemma_18_13_std (J := J) h1.reeb γ h1.mem
  have hF : ψ.IsFor P := ⟨γ, h1.mem, hψ⟩
  set s := SFT.Fredholm.twOrbit h1.reeb hF 0 (UnitaryLoop.isSmooth_one (J₀ := stdCS (n - 1)))
  have hsym : IsSymm (SFT.Fredholm.sumS s.1) := SFT.Fredholm.isSymm_sumS s.2.1
  have hsm : IsLoopSmooth (SFT.Fredholm.sumS s.1) := SFT.Fredholm.isLoopSmooth_sumS s.2.2
  have hgap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (SFT.Fredholm.sumS s.1)), |μ| ≤ W.w m x → μ = 0 := fun m =>
    SFT.Fredholm.spec_sum (W.lt m x) fun μ hμ => SFT.Fredholm.spec_of_admissible h1.reeb hF (h1.adm m) μ (by rwa [SFT.Fredholm.spec_twOrbit] at hμ)
  obtain ⟨G, L, F⟩ := exists_orbFrame 𝒜 h1.reeb hF 0
  have h2 := h1.end_
  rcases h1.sign with rfl | rfl
  · have e : (fun t : ℝ => Φ (ψ.loop ((P.k * t + 0 : ℝ) : S¹))) = fun t => Φ (γ.1 ((1 * P.k * t : ℝ) : S¹)) := funext fun t => by rw [hψ, add_zero, one_mul]
    rw [e] at F
    exact h2.asymForm 𝒜 h hsym hsm (fun m μ hμ hm => hm.2.ne (hgap m μ hμ (by rw [abs_of_neg hm.2]; linarith [hm.1]))) F
  · have F' := F.neg
    have e : (fun t : ℝ => Φ (ψ.loop ((P.k * (-t) + 0 : ℝ) : S¹))) = fun t => Φ (γ.1 ((-1 * P.k * t : ℝ) : S¹)) := funext fun t => by
      rw [hψ, add_zero, show (P.k * -t : ℝ) = -1 * P.k * t by ring]
    rw [e] at F'
    refine h2.asymForm 𝒜 h (isSymm_negLoop hsym) (isLoopSmooth_negLoop hsm) (fun m μ hμ hm => ?_) F'
    exact hm.2.ne (neg_eq_zero.1 (hgap m (-μ) (neg_mem_spec hμ) (by rw [abs_neg, abs_of_neg hm.2]; linarith [hm.1])))

/-- **The linearized operator of a map with ends at periodic orbits has asymptotic forms at all punctures**, and limits at the nodal points. -/
theorem isAsymptotic_mapBundle [T2Space Q] (h : W.IsSmoothCylMap J.Jtilde a u) (ho : HasOrbitEnds W J a u) :
    (mapBundle 𝒜 h).IsAsymptotic (mapTerm 𝒜 a u) :=
  ⟨fun x hx => by
    obtain ⟨φ, ε, c, P, γ, h1⟩ := ho x hx
    exact ⟨_, inferInstance, inferInstance, inferInstance, OrbitEndAt.asymForm 𝒜 h h1⟩, hasNodeLim_mapBundle 𝒜 h⟩

/-! ## 4. Vector fields with asymptotic limits -/

section Fields

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Smooth maps are of every class `H^k_loc`. -/
theorem hloc_of_contMDiff (k : ℕ) {f : X.S → F} (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f z) : SobInvHloc k f y := by
  refine NodedSurface.hloc_congr (NodedSurface.hloc_sum Finset.univ fun i _ => NodedSurface.hloc_of_smooth (χ := fun z => Module.finBasis ℝ F |>.coord i (f z)) ?_
    (Module.finBasis ℝ F i)) (Eventually.of_forall fun z => ?_)
  · filter_upwards [hf] with z hz
    exact (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i)).contDiff.contMDiff.contMDiffAt.comp z hz
  · exact (Module.finBasis ℝ F).sum_repr (f z)

/-- **The operator applied to a smooth map** is a form of every level, if its values on `∂_s` decay at the points with weights. -/
theorem _root_.SFT.EndSystem.EndBundle.cr_mem_forms {B : W.EndBundle F} {T : X.S → F →L[ℝ] E2 →L[ℝ] F} (hT : B.IsZeroOrder T) {f : X.S → F}
    (hf : ∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f y)
    (he : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ ∀ k m, P1WiEnd k (W.w m x) fun p => B.cr T f (X.polar φ p) (X.ds φ (X.polar φ p))) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) :
    B.cr T f ∈ B.forms ℓ m := by
  refine ⟨⟨fun y hy v => ?_, fun y hy => EndSystem.EndBundle.cr_pt _ _ hy⟩, fun x hx => ?_, fun y hy => ?_⟩
  · rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, _root_.add_apply, (B.isForm_dbar f).anti y hy, hT.anti y hy, map_add, neg_add]
  · obtain ⟨φ, hφ, h1⟩ := he x hx
    exact ⟨φ, hφ, h1 _ m⟩
  · obtain ⟨φ, hφ, h1⟩ := hT.smooth y hy
    have : Nonempty X.S := ⟨y⟩
    have hk : 2 ≤ ℓ + m := by omega
    have hn := EndSystem.eventually_notMem hy
    have h2 : ∀ k, ∀ᶠ z in 𝓝 y, SobInvHloc k f z := fun k => (eventually_eventually_nhds.2 hn).mono fun z hz => hloc_of_contMDiff k (hz.mono fun z' hz' => hf z' hz')
    have c1 := sobInvHloc_mul (X := X.conn) (hn.mono fun z hz => B.P_coeff.smooth z hz) (NodedSurface.hloc_d hk (h2 _) hφ hφ.1 1)
    have c2 := sobInvHloc_mul (X := X.conn) (hn.mono fun z hz => B.K_coeff.smooth z hz) (NodedSurface.hloc_d hk (h2 _) hφ hφ.1 Complex.I)
    have c3 : SobInvHloc (ℓ + m) (fun z => B.P z (X.d f z (X.vec φ z 1)) + B.K z (X.d f z (X.vec φ z Complex.I))) y := SobInvAt.add c1 c2
    have c4 := sobInvHloc_mul (X := X.conn) h1 (h2 (ℓ + m)).self_of_nhds
    refine ⟨φ, hφ, NodedSurface.hloc_congr (hloc_add (NodedSurface.hloc_clm c3 ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ F)) c4) ?_⟩
    filter_upwards [hn, φ.open_source.mem_nhds hφ.1] with z hz hzs
    rw [EndSystem.EndBundle.cr_off _ _ hz, _root_.add_apply, EndSystem.EndBundle.dbar_apply B f hz, hφ.J_vec hzs, mul_one]; rfl

/-- **Linear families of constants.** -/
def _root_.SFT.EndSystem.EndBundle.EndFields.compLin {B : W.EndBundle F} {T : X.S → F →L[ℝ] E2 →L[ℝ] F} {C C' : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup C'] [NormedSpace ℝ C'] (Z : B.EndFields T C) (R : C' →ₗ[ℝ] C) : B.EndFields T C' where
  X := Z.X ∘ₗ R
  smooth z := Z.smooth (R z)
  proj z := Z.proj (R z)
  mem z := Z.mem (R z)

/-- The sum of families of constants. -/
def _root_.SFT.EndSystem.EndBundle.EndFields.pi {B : W.EndBundle F} {T : X.S → F →L[ℝ] E2 →L[ℝ] F} {κ : Type} [Fintype κ] {C : Type} [NormedAddCommGroup C]
    [NormedSpace ℝ C] (Z : κ → B.EndFields T C) : B.EndFields T (κ → C) where
  X := ∑ i, (Z i).X ∘ₗ LinearMap.proj i
  smooth z y hy := by
    have e : ((∑ i, (Z i).X ∘ₗ LinearMap.proj i : (κ → C) →ₗ[ℝ] X.S → F) z) = fun y => ∑ i, (Z i).X (z i) y := funext fun y => by simp
    rw [e]
    exact ContMDiffAt.sum fun i _ => (Z i).smooth (z i) y hy
  proj z y hy := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Z i).proj (z i) y hy
  mem z ℓ m hℓ := by
    have e : ((∑ i, (Z i).X ∘ₗ LinearMap.proj i : (κ → C) →ₗ[ℝ] X.S → F) z) = ∑ i, (Z i).X (z i) := by simp
    rw [e]
    have key : ∀ s : Finset κ, (∀ y ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ (∑ i ∈ s, (Z i).X (z i)) y) ∧ B.cr T (∑ i ∈ s, (Z i).X (z i)) ∈ B.forms ℓ m := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨fun y _ => by rw [Finset.sum_empty]; exact contMDiffAt_const, ?_⟩
        have h0 : B.cr T (0 : X.S → F) = 0 := funext fun y => by
          by_cases hy : y ∈ W.pts
          · rw [EndSystem.EndBundle.cr_pt _ _ hy]; rfl
          · have h1 : X.d (0 : X.S → F) y = 0 := mfderiv_const
            ext v
            rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, EndSystem.EndBundle.dbar_apply _ _ hy, h1]
            simp
        rw [Finset.sum_empty, h0]
        exact zero_mem _
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        refine ⟨fun y hy => ((Z i).smooth (z i) y hy).add (ih.1 y hy), ?_⟩
        have h1 : B.cr T ((Z i).X (z i) + ∑ i ∈ s, (Z i).X (z i)) = B.cr T ((Z i).X (z i)) + B.cr T (∑ i ∈ s, (Z i).X (z i)) := funext fun y =>
          EndSystem.EndBundle.cr_add T (fun y hy => ((Z i).smooth (z i) y hy).mdifferentiableAt (by simp)) (fun y hy => (ih.1 y hy).mdifferentiableAt (by simp)) y
        rw [h1]
        exact add_mem ((Z i).mem (z i) ℓ m hℓ) ih.2
    exact (key Finset.univ).2

end Fields

/-! ## 5. The constants at the punctures -/

section Constants

variable (h : W.IsSmoothCylMap J.Jtilde a u)

variable (W a u J) in
/-- A coordinate at the puncture `x` in which the map converges, and a cut-off function with support in its domain. -/
structure PunctData (x : X.S) where
  φ : OpenPartialHomeomorph X.S ℂ
  A : ℝ
  c : ℝ
  q : ℝ → Q
  end_ : CylEndAt W J.Jtilde a u x φ A c q
  χ : X.S → ℝ
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ
  supp : tsupport χ ⊆ φ.source
  near : ∀ᶠ y in 𝓝 x, χ y = 1
  off : ∀ x' ∈ W.pts, x' ≠ x → ∀ᶠ y in 𝓝 x', χ y = 0

theorem exists_punctData (hx : x ∈ W.pts) (h1 : CylEndAt W J.Jtilde a u x φ A c q) : ∃ D : PunctData W J a u x, D.φ = φ ∧ D.A = A ∧ D.c = c ∧ D.q = q := by
  have hU : IsOpen (φ.source ∩ (W.pts \ {x})ᶜ) := φ.open_source.inter (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl
  obtain ⟨χ, hχ⟩ := EndSystem.exists_cut (W := W) (C := {x}) isClosed_singleton hU (singleton_subset_iff.2 ⟨h1.hol.1, fun h' => h'.2 rfl⟩)
  refine ⟨⟨φ, A, c, q, h1, χ.χ, χ.smooth, χ.supp.trans inter_subset_left, ?_, fun x' hx' hne => ?_⟩, rfl, rfl, rfl, rfl⟩
  · filter_upwards [χ.near x hx] with y hy; rw [hy, hχ x rfl]
  · have h2 : x' ∉ tsupport χ.χ := fun h' => (χ.supp h').2 ⟨hx', hne⟩
    filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h2] with y hy using image_eq_zero_of_notMem_tsupport hy

namespace PunctData

variable (D : PunctData W J a u x)

/-- `(b, λ (Φ ∘ q)'(t))`, as a function of `φ = e^{-2π(s+it)}`. -/
def cst (z : ℝ × ℝ) (y : X.S) : ℝ × (ι → ℝ) := (z.1, z.2 • deriv (fun t => Φ (D.q t)) (SFT.cyl (D.φ y)).2)

/-- **The vector field with the limit `(b, λ (Φ ∘ q)'(t))`** at the puncture. -/
def field (z : ℝ × ℝ) (y : X.S) : ℝ × (ι → ℝ) := D.χ y • 𝒜.aP (Φ (u y)) (D.cst (Φ := Φ) z y)

include 𝒜 in
lemma smooth_cst (hy : y ∈ D.φ.source) (h0 : D.φ y ≠ 0) (z : ℝ × ℝ) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (D.cst (Φ := Φ) z) y := by
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (D.q t)) := (contDiff_infty_iff_deriv.1 (D.end_.smooth_loop 𝒜)).2
  obtain ⟨c, hc, h1⟩ := exists_local_cyl_eq (D.end_.hol.smooth y hy) h0
  have h2 := h1 (fun p : ℝ × ℝ => deriv (fun t => Φ (D.q t)) p.2) fun s t => D.end_.per_deriv t
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) ∞ (fun y => deriv (fun t => Φ (D.q t)) (c y).2) y :=
    (hl'.comp contDiff_snd).contMDiff.contMDiffAt.comp y hc
  have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ι → ℝ) ∞ (fun y => z.2 • deriv (fun t => Φ (D.q t)) (c y).2) y :=
    (z.2 • ContinuousLinearMap.id ℝ (ι → ℝ)).contDiff.contMDiff.contMDiffAt.comp y h3
  have h5 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (fun y => (z.1, z.2 • deriv (fun t => Φ (D.q t)) (c y).2)) y := contMDiffAt_const.prodMk_space h4
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [h2] with y' hy'
  exact Prod.ext rfl (congrArg (z.2 • ·) hy')

include h in
theorem smooth_field (hx : x ∈ W.pts) (hy : y ∉ W.pts) (z : ℝ × ℝ) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) ∞ (D.field 𝒜 z) y := by
  by_cases hs : y ∈ tsupport D.χ
  · have h1 := D.supp hs
    have h0 : D.φ y ≠ 0 := fun h0 => hy (by rwa [D.φ.injOn h1 D.end_.hol.1 (h0.trans D.end_.hol.2.1.symm)])
    exact (D.smooth y).smul ((𝒜.contDiff_aP.contMDiff.contMDiffAt.comp y (smooth_emb 𝒜 (h.smooth y hy).2)).clm_apply (D.smooth_cst 𝒜 h1 h0 z))
  · refine (contMDiffAt_const (c := (0 : ℝ × (ι → ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport D.χ).isOpen_compl.mem_nhds hs] with y' hy'
    rw [field, image_eq_zero_of_notMem_tsupport hy', zero_smul]

theorem proj_field (z : ℝ × ℝ) (y : X.S) : 𝒜.aP (Φ (u y)) (D.field 𝒜 z y) = D.field 𝒜 z y := by rw [field, map_smul, 𝒜.aP_aP]

/-- The field in polar coordinates converges to the constants. -/
theorem asy_field (h : W.IsSmoothCylMap J.Jtilde a u) (z : ℝ × ℝ) : Asy (fun m => W.w m x) (fun p => D.field 𝒜 z (X.polar D.φ p))
    fun p => (z.1, z.2 • deriv (fun t => Φ (D.q t)) p.2) := by
  have h1 := D.end_
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (D.q t)) := (contDiff_infty_iff_deriv.1 hl).2
  have hs : ContDiff ℝ ∞ fun t => z.2 • deriv (fun t => Φ (D.q t)) t := (z.2 • ContinuousLinearMap.id ℝ (ι → ℝ)).contDiff.comp hl'
  have hw : ContDiff ℝ ∞ fun t => (z.1, z.2 • deriv (fun t => Φ (D.q t)) t) := contDiff_const.prodMk hs
  have hwp : ∀ t, (z.1, z.2 • deriv (fun t => Φ (D.q t)) (t + 1)) = (z.1, z.2 • deriv (fun t => Φ (D.q t)) t) := fun t => by
    have := h1.per_deriv (Φ := Φ) t
    rw [this]
  have h2 := (h1.asy_emb 𝒜 (h.eventually x).2).prodMk (Asy.refl (fun m => (W.w_pos m x).le) (bddEnd_loop hw hwp))
  have h3 := h2.comp_loop (w := fun t => (Φ (D.q t), (z.1, z.2 • deriv (fun t => Φ (D.q t)) t))) (hl.prodMk hw)
    (fun t => by have := h1.per_loop (Φ := Φ) t; rw [this, hwp]) (G := fun p : (ι → ℝ) × ℝ × (ι → ℝ) => 𝒜.aP p.1 p.2)
    ((𝒜.contDiff_aP.comp contDiff_fst).clm_apply contDiff_snd)
  obtain ⟨s, hs⟩ := h1.hol.exists_polar_mem (nhdsWithin_le_nhds D.near)
  refine h3.congr (s := s) (fun p hp => ?_) fun p _ => ?_
  · obtain ⟨e1, e2⟩ := hs p hp
    have e3 : D.φ (X.polar D.φ p) = expPolar p := D.φ.right_inv e1
    have e4 := per_cyl (G := fun p : ℝ × ℝ => deriv (fun t => Φ (D.q t)) p.2) (fun s t => h1.per_deriv t) p
    rw [field, show D.χ (X.polar D.φ p) = 1 from e2, one_smul, cst, e3, e4]
  · have h4 := h1.tan_deriv 𝒜 p.2
    have h5 := congrArg Prod.snd h4
    rw [Ambient.aP, idProd_apply] at h5 ⊢
    exact Prod.ext rfl (by rw [map_smul]; exact congrArg (z.2 • ·) h5)

/-- **The operator maps the constants to forms which decay**: the limit is in the kernel of the limit operator. -/
theorem end_field (hx : x ∈ W.pts) (z : ℝ × ℝ) (k m : ℕ) : P1WiEnd k (W.w m x) fun p =>
    (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (D.field 𝒜 z) (X.polar D.φ p) (X.ds D.φ (X.polar D.φ p)) := by
  have h1 := D.end_
  have hl := h1.smooth_loop 𝒜
  have hl' : ContDiff ℝ ∞ (deriv fun t => Φ (D.q t)) := (contDiff_infty_iff_deriv.1 hl).2
  have hl'' : ContDiff ℝ ∞ (deriv (deriv fun t => Φ (D.q t))) := (contDiff_infty_iff_deriv.1 hl').2
  have hs' : ContDiff ℝ ∞ fun t => z.2 • deriv (fun t => Φ (D.q t)) t := (z.2 • ContinuousLinearMap.id ℝ (ι → ℝ)).contDiff.comp hl'
  have hs'' : ContDiff ℝ ∞ fun t => z.2 • deriv (deriv fun t => Φ (D.q t)) t := (z.2 • ContinuousLinearMap.id ℝ (ι → ℝ)).contDiff.comp hl''
  have a1 := h1.asy_emb 𝒜 (h.eventually x).2
  have a2 := D.asy_field 𝒜 h z
  have a3 := h1.lim_term 𝒜 (h.eventually x).1 (h.eventually x).2
  obtain ⟨a4, a5⟩ := a2.fderiv
  have e2 : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => (z.1, z.2 • deriv (fun t => Φ (D.q t)) p.2)) p (1, 0) = 0 ∧
      fderiv ℝ (fun p : ℝ × ℝ => (z.1, z.2 • deriv (fun t => Φ (D.q t)) p.2)) p (0, 1) = (0, z.2 • deriv (deriv fun t => Φ (D.q t)) p.2) := fun p => by
    have g1 : HasFDerivAt (fun p : ℝ × ℝ => (z.1, z.2 • deriv (fun t => Φ (D.q t)) p.2)) _ p :=
      (hasFDerivAt_const z.1 p).prodMk ((((hl'.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_smul z.2)
    rw [g1.fderiv]
    constructor
    · refine Prod.ext rfl ?_
      simp
    · refine Prod.ext rfl ?_
      simp
  have a4' := a4.congr (s := 0) (fun _ _ => rfl) (fun p _ => (e2 p).1)
  have a5' := a5.congr (s := 0) (fun _ _ => rfl) (fun p _ => (e2 p).2)
  have p1 := h1.per_loop (Φ := Φ)
  have p2 := h1.per_deriv (Φ := Φ)
  have p3 : ∀ t, deriv (deriv fun t => Φ (D.q t)) (t + 1) = deriv (deriv fun t => Φ (D.q t)) t := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext p2)
  have hz : ContDiff ℝ ∞ fun t => 𝒜.zB (Φ (D.q t)) ((D.A, 0), (0, deriv (fun t => Φ (D.q t)) t)) :=
    𝒜.contDiff_zB.comp (f := fun t => (Φ (D.q t), (((D.A, 0) : ℝ × (ι → ℝ)), ((0 : ℝ), deriv (fun t => Φ (D.q t)) t))))
      (hl.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hl')))
  let G : (ι → ℝ) × ((ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) × ((ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) → ℝ × (ι → ℝ) := fun p =>
    (1 / 2 : ℝ) • (𝒜.aP p.1 p.2.1.1 + 𝒜.aK p.1 p.2.1.2) + p.2.2.1 p.2.2.2
  have hG : ContDiff ℝ ∞ G := by
    have g1 : ContDiff ℝ ∞ fun p : (ι → ℝ) × ((ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) × ((ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) => 𝒜.aP p.1 p.2.1.1 :=
      (𝒜.contDiff_aP.comp contDiff_fst).clm_apply (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))
    have g2 : ContDiff ℝ ∞ fun p : (ι → ℝ) × ((ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) × ((ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) => 𝒜.aK p.1 p.2.1.2 :=
      (𝒜.contDiff_aK.comp contDiff_fst).clm_apply (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
    have g3 : ContDiff ℝ ∞ fun p : (ι → ℝ) × ((ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) × ((ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) => p.2.2.1 p.2.2.2 :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact ((g1.add g2).const_smul (1 / 2 : ℝ)).add g3
  have key := (a1.prodMk ((a4'.prodMk a5').prodMk (a3.prodMk a2))).comp_loop
    (w := fun t => (Φ (D.q t), ((((0 : ℝ × (ι → ℝ))), ((0 : ℝ), z.2 • deriv (deriv fun t => Φ (D.q t)) t)),
      (𝒜.zB (Φ (D.q t)) ((D.A, 0), (0, deriv (fun t => Φ (D.q t)) t)), (z.1, z.2 • deriv (fun t => Φ (D.q t)) t)))))
    (hl.prodMk ((contDiff_const.prodMk (contDiff_const.prodMk hs'')).prodMk (hz.prodMk (contDiff_const.prodMk hs'))))
    (fun t => by
      have q1 := p1 t
      have q2 := p2 t
      have q3 := p3 t
      rw [q1, q2, q3]) hG
  obtain ⟨s, hs⟩ := h1.hol.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine (key.cls k m).congr (s₁ := s) fun p hp => ?_
  obtain ⟨e1, e2⟩ := hs p hp
  have e3 := h1.hol.fderiv_st e1 (((D.smooth_field 𝒜 h hx e2 z).mdifferentiableAt (by simp)))
  have e4 := 𝒜.zB_loop (γ := D.q) (g := fun t => Φ (D.q t)) (fun _ => rfl) hl (h1.tan_deriv 𝒜) (h1.eq_amb 𝒜) z.1 z.2 p.2
  have e5 : G (Φ (D.q p.2), ((((0 : ℝ × (ι → ℝ))), ((0 : ℝ), z.2 • deriv (deriv fun t => Φ (D.q t)) p.2)),
      (𝒜.zB (Φ (D.q p.2)) ((D.A, 0), (0, deriv (fun t => Φ (D.q t)) p.2)), (z.1, z.2 • deriv (fun t => Φ (D.q t)) p.2)))) = 0 := by
    simp only [G, map_zero, zero_add]; exact e4
  rw [e5, sub_zero, EndSystem.EndBundle.cr_off _ _ e2, _root_.add_apply, EndSystem.EndBundle.dbar_apply _ _ e2, ← e3.1, ← e3.2]
  rfl

/-- **The constants at one puncture.** -/
def fields (hx : x ∈ W.pts) : (mapBundle 𝒜 h).EndFields (mapTerm 𝒜 a u) (ℝ × ℝ) where
  X := { toFun := D.field 𝒜
         map_add' := fun z z' => funext fun y => by
          have e : D.cst (Φ := Φ) (z + z') y = D.cst z y + D.cst z' y := Prod.ext rfl (add_smul _ _ _)
          simp only [Pi.add_apply, field, e, map_add, smul_add]
         map_smul' := fun r z => funext fun y => by
          have e : D.cst (Φ := Φ) (r • z) y = r • D.cst z y := Prod.ext rfl (mul_smul _ _ _)
          simp only [Pi.smul_apply, RingHom.id_apply, field, e, map_smul]
          rw [smul_comm] }
  smooth z y hy := D.smooth_field 𝒜 h hx hy z
  proj z y _ := D.proj_field 𝒜 z y
  mem z ℓ m hℓ := by
    refine EndSystem.EndBundle.cr_mem_forms (isZeroOrder_mapTerm 𝒜 h) (fun y hy => D.smooth_field 𝒜 h hx hy z) (fun x' hx' => ?_) hℓ
    by_cases hne : x' = x
    · subst hne
      exact ⟨D.φ, D.end_.hol, D.end_field 𝒜 h hx z⟩
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x'
      refine ⟨φ, hφ, fun k m => ?_⟩
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x').and
        (nhdsWithin_le_nhds (eventually_eventually_nhds.2 (D.off x' hx' hne))))
      refine (EndSystem.EndBundle.end_zero (W.w_pos m x').le).congr (s₁ := s) fun p hp => ?_
      obtain ⟨-, e1, e2⟩ := hs p hp
      have e3 : D.field 𝒜 z =ᶠ[𝓝 (X.polar φ p)] fun _ => 0 := e2.mono fun y hy => by rw [field, hy, zero_smul]
      have e4 : X.d (D.field 𝒜 z) (X.polar φ p) = 0 := by rw [NodedSurface.d, e3.mfderiv_eq]; exact mfderiv_const
      rw [EndSystem.EndBundle.cr_off _ _ e1, _root_.add_apply, EndSystem.EndBundle.dbar_apply _ _ e1, e4, e3.self_of_nhds]
      simp

end PunctData

variable (W J a u) in
/-- A choice of coordinates and cut-off functions at all punctures. -/
abbrev PunctChoice := ∀ x : W.Γ, PunctData W J a u x.1

include h in
theorem nonempty_punctChoice : Nonempty (PunctChoice W J a u) := ⟨fun x => by
  have h1 := h.punct x.1 x.2
  exact (exists_punctData (Or.inl x.2) h1.choose_spec.choose_spec.choose_spec.choose_spec).choose⟩

end Constants

end SFT

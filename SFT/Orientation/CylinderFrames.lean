import SFT.Orientation.LineCylinder
import SFT.Orientation.MapOr
import SFT.Building.DropCylinderAngle
import SFT.Building.IndexOrbitExample

/-!
# The frames of a trivial cylinder

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `(a, u)` be a map which in the coordinate `e^{-2π(s+it)}` at a puncture is **equal** to the cylinder `(ε T s + c, γ(ε k t))` over a periodic orbit. Then the trivialization along the orbit gives a frame of `(a, u)^* T(ℝ × Q)` on the whole domain of the coordinate, in which the linearized operator is exactly `∂_s + J ∂_t + S(t)`.

* `exactFrame`, `zo_exactFrame`: this frame.
* `NodedSurface.IsCylCoord.ds_neg`: `∂_s` in the two coordinates of a cylinder.
* `OrbitData.IsExactAt`, **`OrbitData.exists_limFrames`**: they are frames with the limits given by the trivializations, so they can be used in `mapOr`.
* **`OrbitData.IsCylinder.exists_cylFrames`**: for a trivial cylinder the frames at the two punctures come from one frame, `CylFrames`.
* **`exists_isCylinder`**, `exists_cylFrames_cyl`: the trivial cylinder over every periodic orbit, of every covering number, satisfies all hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold Polyfold.CylinderSobolev
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. The two coordinates of a cylinder -/

/-- **`∂_s` for the coordinate `1/φ` is `-∂_s` for `φ`.** -/
theorem NodedSurface.IsCylCoord.ds_neg {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') (p : ℝ × ℝ) : X.ds φ' (X.polar φ p) = -X.ds φ (X.polar φ p) := by
  have ht : ∀ w, w ∈ φ.target := fun w => h.target ▸ mem_univ w
  have ht' : ∀ w, w ∈ φ'.target := fun w => h.target' ▸ mem_univ w
  have e0 : X.polar φ p = X.polar φ' (-p) := by rw [h.polar_neg, neg_neg]
  have hs' : X.polar φ p ∈ φ'.source := by rw [e0]; exact φ'.map_target (ht' _)
  have hd := (h.neg.hasMFDerivAt hs').mdifferentiableAt
  have hr : ∀ q, φ' (X.polar φ' q) = expPolar q := fun q => φ'.right_inv (ht' _)
  have h1 := (h.pos.fderiv_st (h := φ') (ht (expPolar p)) hd).1
  have h2 := (h.neg.fderiv_st (h := φ') (p := -p) (ht' _) (by rw [← e0]; exact hd)).1
  rw [← e0] at h2
  have e1 : (fun q => φ' (X.polar φ q)) = fun q => expPolar (-q) := funext fun q => by rw [← hr, h.polar_neg, neg_neg]
  have e2 : (fun q => φ' (X.polar φ' q)) = expPolar := funext hr
  have dE := (areaP_hasFDerivAt_expPolar (-p)).differentiableAt
  have h3 : fderiv ℝ (fun q => φ' (X.polar φ q)) p (1, 0) = -fderiv ℝ (fun q => φ' (X.polar φ' q)) (-p) (1, 0) := by
    rw [e1, e2]
    have h4 : fderiv ℝ (fun q => expPolar (-q)) p = _ := (dE.hasFDerivAt.comp p (hasFDerivAt_id (𝕜 := ℝ) p).neg).fderiv
    rw [h4]; simp
  have h4 : X.dφ φ' (X.polar φ p) (X.ds φ' (X.polar φ p)) = X.dφ φ' (X.polar φ p) (-X.ds φ (X.polar φ p)) := by
    rw [map_neg]
    exact h2.symm.trans ((neg_eq_iff_eq_neg.2 h3).symm.trans (congrArg _ h1))
  have h5 := congrArg (X.vec φ' (X.polar φ p)) h4
  rwa [h.neg.vec_dφ hs', h.neg.vec_dφ hs'] at h5

/-- The domain of the second coordinate. -/
theorem NodedSurface.IsCylCoord.source' {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') (hz' : z' ∈ connectedComponent z) (hne : z ≠ z') : φ'.source = connectedComponent z \ {z} := by
  have ht : ∀ w, w ∈ φ.target := fun w => h.target ▸ mem_univ w
  have ht' : ∀ w, w ∈ φ'.target := fun w => h.target' ▸ mem_univ w
  ext y
  constructor
  · intro hy
    by_cases h0 : φ' y = 0
    · have e : y = z' := φ'.injOn hy h.neg.1 (h0.trans h.neg.2.1.symm)
      exact ⟨e ▸ hz', fun e' => hne (e'.symm.trans e)⟩
    · have e : y = φ.symm (φ' y)⁻¹ := by rw [← h.inv _ h0, φ'.left_inv hy]
      have h1 : y ∈ φ.source := by rw [e]; exact φ.map_target (ht _)
      refine ⟨(h.source ▸ h1 : y ∈ connectedComponent z \ {z'}).1, fun e' => ?_⟩
      have h2 : φ y = (φ' y)⁻¹ := by conv_lhs => rw [e]
                                     exact φ.right_inv (ht _)
      rw [show y = z from e', h.pos.2.1] at h2
      exact inv_ne_zero h0 (e' ▸ h2.symm)
  · rintro ⟨h1, h2⟩
    by_cases e : y = z'
    · exact e ▸ h.neg.1
    have h3 : y ∈ φ.source := by rw [h.source]; exact ⟨h1, e⟩
    have h0 : φ y ≠ 0 := fun h0 => h2 (φ.injOn h3 h.pos.1 (h0.trans h.pos.2.1.symm))
    have e' : y = φ'.symm (φ y)⁻¹ := by rw [h.inv _ (inv_ne_zero h0), inv_inv, φ.left_inv h3]
    rw [e']; exact φ'.map_target (ht' _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-! ## 2. The frame on the domain of the coordinate -/

section Exact

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}
  (h1 : CylEndAt W J.Jtilde a u x φ A c q) (tgt : φ.target = univ) (pt : ∀ y ∈ φ.source, y ∈ W.pts → y = x) (hx : x ∈ W.pts) (ha : ∀ p, a (X.polar φ p) = A * p.1 + c) (hu : ∀ p, u (X.polar φ p) = q p.2)
  (S : SmLoop V) (gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), μ ∉ Ioo (-W.w m x) 0) {G : ℝ → V →L[ℝ] ℝ × (ι → ℝ)} {L : ℝ → ℝ × (ι → ℝ) →L[ℝ] V} (F : LoopFrame 𝒜 J₀ S.1 (fun t => Φ (q t)) G L)

/-- A periodic function of the angle of `φ`. -/
def angF {Z : Type} (φ : OpenPartialHomeomorph X.S ℂ) (g : ℝ → Z) (y : X.S) : Z := g (SFT.cyl (φ y)).2

include tgt in
theorem angF_polar {Z : Type} {g : ℝ → Z} (hg : ∀ t, g (t + 1) = g t) (p : ℝ × ℝ) : angF φ g (X.polar φ p) = g p.2 := by
  change g (SFT.cyl (φ (φ.symm (expPolar p)))).2 = _
  rw [φ.right_inv (tgt ▸ mem_univ _)]
  exact per_cyl (G := fun q : ℝ × ℝ => g q.2) (fun _ t => hg t) p

include h1 in
theorem exists_polar_eq {y : X.S} (hy : y ∈ φ.source) (hyx : y ≠ x) : ∃ p, X.polar φ p = y := by
  have h0 : φ y ≠ 0 := fun e => hyx (φ.injOn hy h1.hol.1 (e.trans h1.hol.2.1.symm))
  exact ⟨SFT.cyl (φ y), by rw [NodedSurface.polar, expPolar_cyl h0, φ.left_inv hy]⟩

include h1 in
theorem contMDiffAt_angF {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : ℝ → Z} (hs : ContDiff ℝ ∞ g) (hg : ∀ t, g (t + 1) = g t) {y : X.S} (hy : y ∈ φ.source) (hyx : y ≠ x) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Z) ∞ (angF φ g) y :=
  contMDiffAt_cyl (G := fun q : ℝ × ℝ => g q.2) (h1.hol.smooth y hy) (fun e => hyx (φ.injOn hy h1.hol.1 (e.trans h1.hol.2.1.symm))) (hs.comp contDiff_snd).contMDiff fun _ t => hg t

include h1 tgt pt hx ha hu F in
/-- **The operator in this frame is `∂_s + J₀ ∂_t + S(t)`.** -/
theorem zoOf_exact (p : ℝ × ℝ) : zoOf (mapBundle 𝒜 h) (mapTerm 𝒜 a u) φ (angF φ G) (angF φ L) (X.polar φ p) = S.1 (p.2 : S¹) := by
  have ht : ∀ w, w ∈ φ.target := fun w => tgt ▸ mem_univ w
  have hs : X.polar φ p ∈ φ.source := φ.map_target (ht _)
  have hr : φ (X.polar φ p) = expPolar p := φ.right_inv (ht _)
  have hyx : X.polar φ p ≠ x := fun e => expPolar_ne_zero p (by rw [← hr, e, h1.hol.2.1])
  have hW : X.polar φ p ∉ W.pts := fun e => hyx (pt _ hs e)
  have g1 := h1.hol.fderiv_st (h := angF φ G) (ht (expPolar p)) ((contMDiffAt_angF h1 F.smooth_G F.per_G hs hyx).mdifferentiableAt (by simp))
  have g2 := h1.hol.fderiv_st (h := ambMap Φ a u) (ht (expPolar p)) ((smooth_ambMap 𝒜 (h.smooth _ hW).1 (h.smooth _ hW).2).mdifferentiableAt (n := ∞) (by simp))
  have dG : HasFDerivAt (fun r : ℝ × ℝ => G r.2) _ p := (F.smooth_G.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have dq : HasFDerivAt (fun r : ℝ × ℝ => Φ (q r.2)) _ p := ((h1.smooth_loop 𝒜).differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have da : HasFDerivAt (fun r : ℝ × ℝ => A * r.1 + c) _ p := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul A).add_const c
  have e1 : (fun r => angF φ G (X.polar φ r)) = fun r => G r.2 := funext fun r => angF_polar tgt F.per_G r
  have e2 : (fun r => ambMap Φ a u (X.polar φ r)) = fun r => (A * r.1 + c, Φ (q r.2)) := funext fun r => Prod.ext (ha r) (congrArg Φ (hu r))
  rw [e1, dG.fderiv] at g1
  rw [e2, (da.prodMk dq).fderiv] at g2
  have k1 : X.d (angF φ G) (X.polar φ p) (X.ds φ (X.polar φ p)) = 0 := by rw [← g1.1]; simp
  have k2 : X.d (angF φ G) (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) = deriv G p.2 := by rw [← g1.2]; simp
  have k3 : X.d (ambMap Φ a u) (X.polar φ p) (X.ds φ (X.polar φ p)) = (A, 0) := by rw [← g2.1]; simp
  have k4 : X.d (ambMap Φ a u) (X.polar φ p) (X.j.J (X.polar φ p) (X.ds φ (X.polar φ p))) = (0, deriv (fun t => Φ (q t)) p.2) := by rw [← g2.2]; simp
  ext1 v
  rw [zoOf, apply_mapTerm, k1, k2, k3, k4, angF_polar tgt F.per_G, angF_polar tgt F.per_L, mapBundle_K, hu, ← F.eq_zB h1 p.2 v]
  have hK : ∀ w, L p.2 (𝒜.aK (Φ (q p.2)) w) = J₀.J (L p.2 w) := fun w => by
    have e3 : 𝒜.aK (Φ (q p.2)) w = 𝒜.A (Φ (q p.2)) (𝒜.aP (Φ (q p.2)) w) := rfl
    rw [e3, ← F.proj, F.complex, F.inv]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_zero, map_add, map_smul, zero_add, hK]

/-- **The frame on the whole domain of the coordinate.** -/
def exactFrame : (mapBundle 𝒜 h).Frame V (mapTerm 𝒜 a u) where
  φ := φ
  x := x
  hφ := h1.hol
  U := φ.source
  isOpen := φ.open_source
  sub := Subset.rfl
  pt := pt
  off := Or.inl hx
  J₀ := J₀
  S := S.1
  symm := S.2.1
  smooth_S := S.2.2
  gap := gap
  Λ := angF φ G
  Λ' := angF φ L
  smooth y hy hW := contMDiffAt_angF h1 F.smooth_G F.per_G hy fun e => hW (e ▸ hx)
  smooth' y hy hW := contMDiffAt_angF h1 F.smooth_L F.per_L hy fun e => hW (e ▸ hx)
  bdd _ := by simpa only [angF_polar tgt F.per_G] using bddEnd_loop F.smooth_G F.per_G
  bdd' _ := by simpa only [angF_polar tgt F.per_L] using bddEnd_loop F.smooth_L F.per_L
  inv y _ _ v := F.inv _ v
  proj y hy hW v := by
    obtain ⟨p, rfl⟩ := exists_polar_eq h1 hy fun e => hW (e ▸ hx)
    rw [angF_polar tgt F.per_G, angF_polar tgt F.per_L, F.proj, mapBundle_P, hu]
  cplx y hy hW v := by
    obtain ⟨p, rfl⟩ := exists_polar_eq h1 hy fun e => hW (e ▸ hx)
    rw [angF_polar tgt F.per_G, mapBundle_K, hu]
    change 𝒜.A _ (𝒜.aP _ _) = _
    rw [← F.proj, F.inv, F.complex]
  rest _ k m := by
    simp only [zoOf_exact 𝒜 h h1 tgt pt hx ha hu S F, sub_self]
    exact EndSystem.p1WiEnd_zero (W.w_nonneg m x)

end Exact

/-! ## 3. A puncture at which the map is a cylinder -/

namespace OrbitData

variable (𝒪 : OrbitData W J a u)

/-- **The map is equal to the cylinder over the orbit** on the domain of the coordinate at `x`, which is the whole plane. -/
structure IsExactAt (x : W.Γ) : Prop where
  target : (𝒪.φ x).target = univ
  pt : ∀ y ∈ (𝒪.φ x).source, y ∈ W.pts → y = x.1
  a_eq : ∀ p, a (X.polar (𝒪.φ x) p) = 𝒪.ε x * (𝒪.P x).T * p.1 + 𝒪.c x
  u_eq : ∀ p : ℝ × ℝ, u (X.polar (𝒪.φ x) p) = (𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * p.2 : ℝ) : S¹)

variable {𝒪}

/-- **The frame at such a puncture.** -/
theorem IsExactAt.exists_frame {x : W.Γ} (hx : 𝒪.IsExactAt x) : ∃ Θ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u),
    Θ.x = x.1 ∧ Θ.J₀ = sumCS (stdCS (n - 1)) ∧ Θ.loop = 𝒪.loop x ∧ Θ.φ = 𝒪.φ x ∧ Θ.U = (𝒪.φ x).source ∧
      (∀ y, Θ.Λ y = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (SFT.cyl (𝒪.φ x y)).2)) ∧ (∀ y, Θ.Λ' y = oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (SFT.cyl (𝒪.φ x y)).2)) ∧
      (∀ p, Θ.Λ (X.polar (𝒪.φ x) p) = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧ (∀ p, Θ.Λ' (X.polar (𝒪.φ x) p) = oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧
      ∀ p, Θ.zo (X.polar (𝒪.φ x) p) = (𝒪.loop x).1 (p.2 : S¹) := by
  have h1 := 𝒪.end_ x
  have hF := 𝒪.isFor x
  have hψ := 𝒪.hψ x
  have hgap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb x)).1), |μ| ≤ W.w m x.1 → μ = 0 := fun m =>
    SFT.Fredholm.spec_sum (W.lt m x.1) (spec_orbS h1.reeb hF (h1.adm m))
  have F := loopFrame_orb 𝒜 h1.reeb hF
  have h2 := h1.end_
  have key : (∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (𝒪.loop x).1), μ ∉ Ioo (-W.w m x.1) 0) ∧
      LoopFrame 𝒜 (sumCS (stdCS (n - 1))) (𝒪.loop x).1 (fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹))) (fun t => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t)) fun t => oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := by
    rcases h1.sign with he | he
    · have hl : 𝒪.loop x = sumSmLoop (𝒪.orb x) := if_pos he
      have e0 : 𝒪.sk x = (𝒪.P x).k := by rw [sk, he, one_mul]
      have e : (fun t : ℝ => Φ ((𝒪.ψ x).loop (((𝒪.P x).k * t : ℝ) : S¹))) = fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹)) := funext fun t => by rw [hψ, he, one_mul]
      rw [e] at F
      rw [hl, e0]
      exact ⟨fun m μ hμ hm => hm.2.ne (hgap m μ hμ (by rw [abs_of_neg hm.2]; linarith [hm.1])), F⟩
    · have hl : 𝒪.loop x = (sumSmLoop (𝒪.orb x)).neg := if_neg (by rw [he]; norm_num)
      have F' := F.neg
      have e0 : ∀ t : ℝ, 𝒪.sk x * t = (𝒪.P x).k * -t := fun t => by rw [sk, he]; ring
      have e : (fun t : ℝ => Φ ((𝒪.ψ x).loop (((𝒪.P x).k * (-t) : ℝ) : S¹))) = fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹)) := funext fun t => by
        rw [hψ, he, show ((𝒪.P x).k * -t : ℝ) = -1 * (𝒪.P x).k * t by ring]
      rw [e] at F'
      rw [hl]
      simp only [e0]
      refine ⟨fun m μ hμ hm => ?_, F'⟩
      exact hm.2.ne (neg_eq_zero.1 (hgap m (-μ) (neg_mem_spec hμ) (by rw [abs_neg, abs_of_neg hm.2]; linarith [hm.1])))
  obtain ⟨g, F⟩ := key
  exact ⟨exactFrame 𝒜 h h2 hx.target hx.pt (Or.inl x.2) hx.a_eq hx.u_eq (𝒪.loop x) g F, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun p => angF_polar (g := fun t => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t)) hx.target F.per_G p, fun p => angF_polar (g := fun t => oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t)) hx.target F.per_L p,
    fun p => zoOf_exact 𝒜 h h2 hx.target hx.pt (Or.inl x.2) hx.a_eq hx.u_eq (𝒪.loop x) F p⟩

/-- **If the map is a cylinder at every puncture, these frames have the limits given by the trivializations** — they are equal to them — so they can be used for `mapOr`. -/
theorem exists_limFrames (hx : ∀ x, 𝒪.IsExactAt x) : ∃ L : LimFrames 𝒜 h 𝒪, ∀ x, (L.Θ x).U = (𝒪.φ x).source ∧
    (∀ y, (L.Θ x).Λ y = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (SFT.cyl (𝒪.φ x y)).2)) ∧ (∀ p, (L.Θ x).Λ (X.polar (𝒪.φ x) p) = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧
      ∀ p, (L.Θ x).zo (X.polar (𝒪.φ x) p) = (𝒪.loop x).1 (p.2 : S¹) := by
  choose Θ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using fun x => (hx x).exists_frame 𝒜 h
  refine ⟨⟨Θ, h1, fun x => ?_, h2, h3, h4, fun x k m => ?_, fun x k m => ?_⟩, fun x => ⟨h5 x, h6 x, h8 x, h10 x⟩⟩
  · rw [h1, h5]; exact (𝒪.end_ x).end_.hol.1
  · simp only [h4, h8, sub_self]; exact EndSystem.p1WiEnd_zero (W.w_nonneg m _)
  · simp only [h4, h9, sub_self]; exact EndSystem.p1WiEnd_zero (W.w_nonneg m _)

/-! ## 4. Trivial cylinders -/

variable (𝒪) in
/-- **A trivial cylinder with the positive puncture `p` and the negative puncture `n`**: the coordinates are `φ_p` and `φ_n = 1/φ_p`, so the two markers lie on one line; the map is `(T s + c, γ(k t))`; the orbits, the trivializations and the weights at the two ends are the same. -/
structure IsCylinder (p n : W.Γ) : Prop where
  conn : connectedComponent p.1 = univ
  coord : X.IsCylCoord p.1 n.1 (𝒪.φ p) (𝒪.φ n)
  pts : ∀ y ∈ W.pts, y = p.1 ∨ y = n.1
  pos : 𝒪.ε p = 1
  neg : 𝒪.ε n = -1
  P_eq : 𝒪.P n = 𝒪.P p
  ψ_eq : 𝒪.ψ n = 𝒪.ψ p
  a_eq : ∀ q, a (X.polar (𝒪.φ p) q) = (𝒪.P p).T * q.1 + 𝒪.c p
  u_eq : ∀ q : ℝ × ℝ, u (X.polar (𝒪.φ p) q) = (𝒪.γ p).1 (((𝒪.P p).k * q.2 : ℝ) : S¹)
  w_eq : ∀ m, W.w m p.1 = W.w m n.1

namespace IsCylinder

variable {p n' : W.Γ} (hC : 𝒪.IsCylinder p n')
include hC

theorem source : (𝒪.φ p).source = {n'.1}ᶜ := by rw [hC.coord.source, hC.conn]; ext y; simp

theorem ne : p ≠ n' := fun e => by
  have h1 : p.1 ∈ (𝒪.φ p).source := hC.coord.pos.1
  rw [hC.source, e] at h1
  exact h1 rfl

theorem source' : (𝒪.φ n').source = {p.1}ᶜ := by
  rw [NodedSurface.IsCylCoord.source' hC.coord (hC.conn ▸ mem_univ _) fun e => hC.ne (Subtype.ext e), hC.conn]; ext y; simp

/-- The constants at the two ends agree. -/
theorem c_eq : 𝒪.c n' = 𝒪.c p := by
  have h1 := (𝒪.end_ n').end_.a_cls 2 0
  have e : (fun q : ℝ × ℝ => a (X.polar (𝒪.φ n') q) - (𝒪.ε n' * (𝒪.P n').T * q.1 + 𝒪.c n')) = fun _ => 𝒪.c p - 𝒪.c n' := funext fun q => by
    rw [hC.coord.polar_neg, hC.a_eq, hC.neg, hC.P_eq, Prod.fst_neg]; ring
  rw [e] at h1
  have : (comap (Prod.fst : ℝ × ℝ → ℝ) atTop).NeBot := comap_neBot fun t ht => by
    obtain ⟨s, hs⟩ := (Filter.nonempty_of_mem ht); exact ⟨(s, 0), hs⟩
  exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds (tendsto_of_end le_rfl (W.w_pos 0 n'.1) h1))).symm

theorem exact_p : 𝒪.IsExactAt p where
  target := hC.coord.target
  pt y hy hW := (hC.pts y hW).resolve_right fun e => by rw [hC.source] at hy; exact hy e
  a_eq q := by rw [hC.a_eq, hC.pos, one_mul]
  u_eq q := by rw [hC.u_eq, hC.pos, one_mul]

theorem γ_eq : (𝒪.γ n').1 = (𝒪.γ p).1 := by rw [← 𝒪.hψ, ← 𝒪.hψ, hC.ψ_eq]

theorem orb_eq : 𝒪.orb n' = 𝒪.orb p := by
  have key : ∀ (P₁ P₂ : PeriodicOrbit E Q) (ψ₁ ψ₂ : SpecialCoord J (stdCS (n - 1))) (_ : P₁ = P₂) (_ : ψ₁ = ψ₂) (a1 : IsReebOrbit H P₁) (a2 : IsReebOrbit H P₂) (b1 : ψ₁.IsFor P₁) (b2 : ψ₂.IsFor P₂), orbS a1 b1 = orbS a2 b2 := by
    rintro P₁ _ ψ₁ _ rfl rfl _ _ _ _; rfl
  exact key _ _ _ _ hC.P_eq hC.ψ_eq _ _ _ _

theorem loop_p : 𝒪.loop p = sumSmLoop (𝒪.orb p) := if_pos hC.pos

theorem loop_n : 𝒪.loop n' = (sumSmLoop (𝒪.orb p)).neg := by rw [← hC.orb_eq]; exact if_neg (by rw [hC.neg]; norm_num)

theorem exact_n : 𝒪.IsExactAt n' where
  target := hC.coord.target'
  pt y hy hW := (hC.pts y hW).resolve_left fun e => by rw [hC.source'] at hy; exact hy e
  a_eq q := by rw [hC.coord.polar_neg, hC.a_eq, hC.neg, hC.P_eq, hC.c_eq, Prod.fst_neg]; ring
  u_eq q := by rw [hC.coord.polar_neg, hC.u_eq, hC.neg, hC.P_eq, hC.γ_eq, Prod.snd_neg, show ((𝒪.P p).k * -q.2 : ℝ) = -1 * (𝒪.P p).k * q.2 by ring]

theorem all (x : W.Γ) : x = p ∨ x = n' := (hC.pts x.1 (Or.inl x.2)).imp Subtype.ext Subtype.ext

/-- **The frames at the two punctures of a trivial cylinder come from one frame**, the trivialization of the contact planes along the orbit with `∂_a` and the Reeb field; the operator is `∂_s + J ∂_t + S(t)`, `S = 0 ⊕ S₀`. The frames can be used for `mapOr`. -/
theorem exists_cylFrames : ∃ L : LimFrames 𝒜 h 𝒪, Nonempty (CylFrames L.pf p n' (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p))) := by
  obtain ⟨L, hL⟩ := exists_limFrames 𝒜 h fun x => (hC.all x).elim (fun e => e ▸ hC.exact_p) fun e => e ▸ hC.exact_n
  have ex : ∀ y ∉ W.pts, ∃ q, X.polar (𝒪.φ p) q = y := fun y hy => exists_polar_eq (𝒪.end_ p).end_ (by rw [hC.source]; exact fun e => hy (e ▸ Or.inl n'.2)) fun e => hy (e ▸ Or.inl p.2)
  have ekp : 𝒪.sk p = (𝒪.P p).k := by rw [sk, hC.pos, one_mul]
  have ekn : 𝒪.sk n' = -(𝒪.P p).k := by rw [sk, hC.neg, hC.P_eq]; ring
  have lp : (L.Θ p).S = (sumSmLoop (𝒪.orb p)).1 := congrArg Subtype.val ((L.loop p).trans hC.loop_p)
  have ln : (L.Θ n').S = (sumSmLoop (𝒪.orb p)).neg.1 := congrArg Subtype.val ((L.loop n').trans hC.loop_n)
  refine ⟨L, ⟨{
    γp := .refl ℝ _
    γn := .refl ℝ _
    ne := hC.ne
    pts := hC.pts
    Up := fun y hy => ?_
    Un := fun y hy => ?_
    tgt_p := fun q => ?_
    tgt_n := fun q => ?_
    polar := fun q => ?_
    ds := fun y hy => ?_
    frame := fun y hy v => ?_
    Jp := fun v => ?_
    Jn := fun v => ?_
    Sp := fun t v => ?_
    Sn := fun t v => ?_
    zo := fun q v => ?_
    w := fun m => ?_ }⟩⟩
  · change y ∈ (L.Θ p).U; rw [(hL p).1, hC.source]; exact hy
  · change y ∈ (L.Θ n').U; rw [(hL n').1, hC.source']; exact hy
  · change _ ∈ (L.Θ p).φ.target; rw [L.chart, hC.coord.target]; exact mem_univ _
  · change _ ∈ (L.Θ n').φ.target; rw [L.chart, hC.coord.target']; exact mem_univ _
  · change X.polar (L.Θ n').φ q = X.polar (L.Θ p).φ (-q); rw [L.chart, L.chart]; exact hC.coord.polar_neg q
  · change X.ds (L.Θ n').φ y = -X.ds (L.Θ p).φ y
    obtain ⟨q, rfl⟩ := ex y hy
    rw [L.chart, L.chart]; exact hC.coord.ds_neg q
  · change (L.Θ n').Λ y v = (L.Θ p).Λ y v
    obtain ⟨q, rfl⟩ := ex y hy
    have e : X.polar (𝒪.φ p) q = X.polar (𝒪.φ n') (-q) := by rw [hC.coord.polar_neg, neg_neg]
    rw [(hL p).2.2.1, e, (hL n').2.2.1, ekp, ekn, hC.P_eq, hC.ψ_eq, Prod.snd_neg, neg_mul_neg]
  · change _ = (L.Θ p).J₀.J v; rw [L.cx]; rfl
  · change _ = (L.Θ n').J₀.J v; rw [L.cx]; rfl
  · change _ = (L.Θ p).S t v; rw [lp]; rfl
  · change _ = (L.Θ n').S t v; rw [ln]; rfl
  · change (L.Θ p).zo (X.polar (L.Θ p).φ q) v = _
    rw [L.chart, (hL p).2.2.2, hC.loop_p]; rfl
  · change W.w m (L.Θ p).x = W.w m (L.Θ n').x
    rw [L.at_x, L.at_x]; exact hC.w_eq m

end IsCylinder

end OrbitData

/-! ## 5. The trivial cylinder over a periodic orbit -/

section Cylinder

variable {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ} {hlt : ∀ m, δ m < 2 * Real.pi}

local notation "Wc" => cylSys δ h0 hmono hlt

theorem isCylCoord_sphere : (spheres Unit).IsCylCoord (sp () zeroS) (sp () inftyS) (liftChart (I := Unit) () zetaS) (liftChart (I := Unit) () etaS) where
  pos := (isPolar_zeta (I := Unit) () 0).1
  neg := (isPolar_eta (I := Unit) () 0).1
  target := by rw [liftChart_target, zetaS_target]
  target' := by rw [liftChart_target, etaS_target]
  source := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    ext y
    obtain ⟨⟨⟩, q, rfl⟩ := sp_surj y
    rw [liftChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    constructor
    · rintro ⟨r, hr, e⟩
      have e' : r = q := (sp_inj.1 e).2
      exact ⟨mem_univ _, fun e2 => mem_zetaS_source.1 (e' ▸ hr) (sp_inj.1 e2).2⟩
    · rintro ⟨-, h⟩
      exact ⟨q, mem_zetaS_source.2 fun e => h (by rw [e]; rfl), rfl⟩
  inv w hw := by rw [liftChart_symm, liftChart_symm, eta_symm hw]

open Classical in
/-- **The trivial cylinder over every periodic orbit is a trivial cylinder in this sense**, for every trivialization `ψ` along the orbit. -/
theorem exists_isCylinder (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (ψ : SpecialCoord J (stdCS (n - 1))) (hψ : ψ.loop = γ.1) :
    ∃ 𝒪 : OrbitData Wc J (cylA P) (cylU P γ), 𝒪.IsCylinder ⟨sp () zeroS, Or.inl rfl⟩ ⟨sp () inftyS, Or.inr rfl⟩ ∧ (∀ x, 𝒪.P x = P) ∧ ∀ x, 𝒪.ψ x = ψ := by
  have hne : (sp () inftyS : (spheres Unit).S) ≠ sp () zeroS := fun h => zeroS_ne_inftyS (sp_inj.1 h).2.symm
  let 𝒪 : OrbitData Wc J (cylA P) (cylU P γ) := {
    φ := fun x => if x.1 = sp () zeroS then liftChart (I := Unit) () zetaS else liftChart (I := Unit) () etaS
    ε := fun x => if x.1 = sp () zeroS then 1 else -1
    c := fun _ => 0
    P := fun _ => P
    γ := fun _ => γ
    end_ := fun ⟨x, hx⟩ => by
      rcases hx with rfl | rfl
      · simp only [if_true]
        exact ⟨Or.inl rfl, hP, hγ, ha, cyl_end_pos hP hγ⟩
      · simp only [if_neg hne]
        exact ⟨Or.inr rfl, hP, hγ, ha, cyl_end_neg hP hγ⟩
    ψ := fun _ => ψ
    hψ := fun _ => hψ }
  have e1 : 𝒪.φ ⟨sp () zeroS, Or.inl rfl⟩ = liftChart (I := Unit) () zetaS := if_pos rfl
  have e2 : 𝒪.φ ⟨sp () inftyS, Or.inr rfl⟩ = liftChart (I := Unit) () etaS := if_neg hne
  refine ⟨𝒪, {
    conn := PreconnectedSpace.connectedComponent_eq_univ _
    coord := by rw [e1, e2]; exact isCylCoord_sphere
    pts := fun y hy => by rwa [cylSys_pts] at hy
    pos := if_pos rfl
    neg := if_neg hne
    P_eq := rfl
    ψ_eq := rfl
    a_eq := fun q => ?_
    u_eq := fun q => ?_
    w_eq := fun _ => rfl }, fun _ => rfl, fun _ => rfl⟩
  · rw [e1]
    change cylA P _ = P.T * q.1 + 0
    rw [polar_zeta, cylA_sp, zetaS_symm_apply, cyl_expPolar_fst, add_zero]
  · rw [e1]
    change cylU P γ _ = γ.1 ((P.k * q.2 : ℝ) : S¹)
    rw [polar_zeta, cylU_sp, zetaS_symm_apply, per_cyl (G := fun q => coverCurve γ P.k q.2) (fun _ _ => coverCurve_add_one _ _ _), coverCurve]

/-- **The hypotheses `CylFrames` can be satisfied**: for the bundle of the trivial cylinder over every periodic orbit. -/
theorem exists_cylFrames_cyl (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (ψ : SpecialCoord J (stdCS (n - 1))) (hψ : ψ.loop = γ.1) :
    ∃ (𝒪 : OrbitData Wc J (cylA P) (cylU P γ)) (L : LimFrames 𝒜 (isSmoothCylMap_cyl (h0 := h0) (hmono := hmono) (hlt := hlt) hP hγ) 𝒪) (p n' : (Wc).Γ), Nonempty (CylFrames L.pf p n' (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p))) := by
  obtain ⟨𝒪, hC, -, -⟩ := exists_isCylinder (h0 := h0) (hmono := hmono) (hlt := hlt) hP hγ ha ψ hψ
  obtain ⟨L, hL⟩ := hC.exists_cylFrames 𝒜 (isSmoothCylMap_cyl hP hγ)
  exact ⟨𝒪, L, _, _, hL⟩

end Cylinder

end SFT

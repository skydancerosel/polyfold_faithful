import SFT.Building.AreaZeroLocal
import SFT.Building.NeckEnergy
import SFT.Building.OrderedCompactness
import SFT.Building.ConvergesElliptic

/-!
# Holomorphic maps on open subsets of the plane

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.1–5.3.

* `IsPlaneCurve J O a u`: `(a, u)` is a `J̃`-holomorphic map from the open set `O ⊆ ℂ` to `ℝ × Q`.
* `omDens`, `lamDensC`: the densities of `u^*ω` and of `(φ ∘ a) da ∧ u^*λ`; both are nonnegative along holomorphic maps, and the second one is `φ(a) (a_s² + a_t²)`.
* `IsPlaneCurve.isLocalCurve`, `isPlaneCurve_of_ambient`: the equation in an ambient vector space.
* `IsPlaneCurve.affine`: translations and dilations of the plane, and the shift of `a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

variable (E) in
/-- The differential of a map from the plane to `Q`. -/
def dQ (u : ℂ → Q) (z : ℂ) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z

variable [FiniteDimensional ℝ E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **`(a, u) : O → ℝ × Q` is `J̃`-holomorphic**: `∂_t (a, u) = J̃(u) ∂_s (a, u)` in the coordinate `z = s + i t`. -/
structure IsPlaneCurve (J : H.CompatibleJ) (O : Set ℂ) (a : ℂ → ℝ) (u : ℂ → Q) : Prop where
  smooth_a : ContDiffOn ℝ ∞ a O
  smooth_u : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u O
  holo : ∀ z ∈ O, (fderiv ℝ a z Complex.I, dQ E u z Complex.I) = J.Jtilde (u z) (fderiv ℝ a z 1, dQ E u z 1)

variable (H) in
/-- The density `ω(u_s, u_t)` of `u^*ω`. -/
def omDens (u : ℂ → Q) (z : ℂ) : ℝ := H.om (u z) ![dQ E u z 1, dQ E u z Complex.I]

/-- The density `φ(a) (a_s² + a_t²)`, which is the one of `(φ ∘ a) da ∧ u^*λ` along holomorphic maps (`IsPlaneCurve.lam_eq`). -/
def gradDens (φ : ℝ → ℝ) (a : ℂ → ℝ) (z : ℂ) : ℝ := φ (a z) * (fderiv ℝ a z 1 ^ 2 + fderiv ℝ a z Complex.I ^ 2)

variable {J : H.CompatibleJ} {O O' : Set ℂ} {a : ℂ → ℝ} {u : ℂ → Q} {z : ℂ}

namespace IsPlaneCurve

theorem mono (h : IsPlaneCurve J O a u) (hO : O' ⊆ O) : IsPlaneCurve J O' a u := ⟨h.smooth_a.mono hO, h.smooth_u.mono hO, fun z hz => h.holo z (hO hz)⟩

/-- **The equation in components**: `a_t = -λ(u_s)`, `a_s = λ(u_t)`, `u_t = a_s R + J u_s`. -/
theorem eqs (h : IsPlaneCurve J O a u) (hz : z ∈ O) : fderiv ℝ a z Complex.I = -H.lam (u z) ![dQ E u z 1] ∧ dQ E u z Complex.I = fderiv ℝ a z 1 • H.reeb (u z) + J.J (u z) (dQ E u z 1) ∧
    fderiv ℝ a z 1 = H.lam (u z) ![dQ E u z Complex.I] := by
  have h1 := h.holo z hz
  rw [J.Jtilde_apply] at h1
  have h2 : fderiv ℝ a z Complex.I = -H.lam (u z) ![dQ E u z 1] := congrArg Prod.fst h1
  have h3 : dQ E u z Complex.I = fderiv ℝ a z 1 • H.reeb (u z) + J.J (u z) (dQ E u z 1) := congrArg Prod.snd h1
  refine ⟨h2, h3, ?_⟩
  have h4 : H.lam (u z) ![J.J (u z) (dQ E u z 1)] = 0 := H.mem_xi.1 (J.mem_xi _ _)
  rw [h3, H.lam_add, H.lam_smul, H.lam_reeb, h4, mul_one, add_zero]

/-- `u^*ω ≥ 0`. -/
theorem omDens_nonneg [CompactSpace Q] (h : IsPlaneCurve J O a u) (hz : z ∈ O) : 0 ≤ omDens H u z := by
  obtain ⟨C, hC, hle⟩ := exists_dlam_le J
  have h1 := (hle (u z) (dQ E u z 1) (-fderiv ℝ a z 1)).2
  have h2 := (h.eqs hz).2.1
  have h3 : (-fderiv ℝ a z 1) • H.reeb (u z) - J.J (u z) (dQ E u z 1) = -(dQ E u z Complex.I) := by rw [h2, neg_smul]; abel
  rw [h3, ← twoL_apply, map_neg] at h1
  have h4 : H.om (u z) ![dQ E u z 1, dQ E u z Complex.I] = -H.om (u z) ![dQ E u z Complex.I, dQ E u z 1] := two_swap _ _ _
  rw [omDens, h4, ← twoL_apply]
  exact h1

/-- **`(da ∧ u^*λ)(∂_s, ∂_t) = a_s² + a_t²`.** -/
theorem lam_eq (h : IsPlaneCurve J O a u) (hz : z ∈ O) :
    fderiv ℝ a z 1 * H.lam (u z) ![dQ E u z Complex.I] - H.lam (u z) ![dQ E u z 1] * fderiv ℝ a z Complex.I = fderiv ℝ a z 1 ^ 2 + fderiv ℝ a z Complex.I ^ 2 := by
  obtain ⟨h1, -, h3⟩ := h.eqs hz
  rw [← h3, show H.lam (u z) ![dQ E u z 1] = -fderiv ℝ a z Complex.I by linarith]; ring

/-- **Without area, `du = -(da ∘ i) ⊗ R`.** -/
theorem du_of_om (h : IsPlaneCurve J O a u) (hz : z ∈ O) (h0 : omDens H u z = 0) (v : ℂ) : dQ E u z v = -(fderiv ℝ a z (Complex.I * v)) • H.reeb (u z) := by
  obtain ⟨h1, h2, h3⟩ := h.eqs hz
  have h4 : dQ E u z 1 = H.lam (u z) ![dQ E u z 1] • H.reeb (u z) := by
    refine eq_reeb_of_om_eq_zero J _ (r := fderiv ℝ a z 1) ?_
    rw [← h2]; exact h0
  have h5 : dQ E u z 1 = -(fderiv ℝ a z Complex.I) • H.reeb (u z) := by rw [h1, neg_neg]; exact h4
  have h6 : dQ E u z Complex.I = fderiv ℝ a z 1 • H.reeb (u z) := by
    rw [h2, h5, map_smul, J.reeb, smul_zero, add_zero]
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hv' : Complex.I * v = v.re • Complex.I + (-v.im) • (1 : ℂ) := by apply Complex.ext <;> simp
  rw [hv']
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h5, h6, smul_smul, smul_smul, ← add_smul]
  congr 1; simp only [smul_eq_mul]; ring

/-- Affine changes of the coordinate and shifts of `a`. -/
theorem affine (h : IsPlaneCurve J O a u) (hO : IsOpen O) {x : ℂ} {t : ℝ} (hm : MapsTo (fun w : ℂ => x + t • w) O' O) (c : ℝ) : IsPlaneCurve J O' (fun w => a (x + t • w) - c) fun w => u (x + t • w) := by
  have hg : ContDiff ℝ ∞ fun w : ℂ => x + t • w := by fun_prop
  refine ⟨(h.smooth_a.comp hg.contDiffOn hm).sub contDiffOn_const, h.smooth_u.comp hg.contMDiff.contMDiffOn hm, fun w hw => ?_⟩
  have h1 : fderiv ℝ (fun w => a (x + t • w) - c) w = t • fderiv ℝ a (x + t • w) := ((fderiv_rescale ((h.smooth_a.contDiffAt (hO.mem_nhds (hm hw))).differentiableAt (by simp))).sub_const c).fderiv
  have h2 : HasFDerivAt (fun w : ℂ => x + t • w) (t • ContinuousLinearMap.id ℝ ℂ) w := ((hasFDerivAt_id w).const_smul t).const_add x
  have h3 : dQ E (fun w => u (x + t • w)) w = (dQ E u (x + t • w)).comp (t • ContinuousLinearMap.id ℝ ℂ) :=
    ((((h.smooth_u.contMDiffAt (hO.mem_nhds (hm hw))).mdifferentiableAt (by simp)).hasMFDerivAt).comp w h2.hasMFDerivAt).mfderiv
  have h4 : ∀ v : ℂ, dQ E (fun w => u (x + t • w)) w v = t • dQ E u (x + t • w) v := fun v => by
    rw [h3, ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have h5 : ∀ v : ℂ, (fderiv ℝ (fun w => a (x + t • w) - c) w v, dQ E (fun w => u (x + t • w)) w v) = t • (fderiv ℝ a (x + t • w) v, dQ E u (x + t • w) v) := fun v => by rw [h1, h4]; rfl
  rw [h5, h5, map_smul, h.holo _ (hm hw)]

end IsPlaneCurve

/-! ## The equation in an ambient vector space -/

/-- The map `(a, Φ ∘ u)`. -/
def ambC {V : Type} (Φ : Q → V) (a : ℂ → ℝ) (u : ℂ → Q) (z : ℂ) : ℝ × V := (a z, Φ (u z))

section Ambient

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

include 𝒜 in
theorem hasFDerivAt_ambC (ha : DifferentiableAt ℝ a z) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) : HasFDerivAt (ambC Φ a u) ((fderiv ℝ a z).prod ((tanMap E Φ (u z)).comp (dQ E u z))) z :=
  ha.hasFDerivAt.prodMk (hasMFDerivAt_iff_hasFDerivAt.1 ((𝒜.hasMFDerivAt_emb (u z)).comp z hu.hasMFDerivAt))

namespace IsPlaneCurve

include 𝒜 in
theorem hasFDerivAt (h : IsPlaneCurve J O a u) (hO : IsOpen O) (hz : z ∈ O) : HasFDerivAt (ambC Φ a u) ((fderiv ℝ a z).prod ((tanMap E Φ (u z)).comp (dQ E u z))) z :=
  hasFDerivAt_ambC 𝒜 ((h.smooth_a.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) ((h.smooth_u.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))

include 𝒜 in
theorem smooth_amb (h : IsPlaneCurve J O a u) : ContDiffOn ℝ ∞ (ambC Φ a u) O :=
  h.smooth_a.prodMk (𝒜.emb.contMDiff.comp_contMDiffOn h.smooth_u).contDiffOn

/-- **The equation in the ambient space.** -/
theorem isLocalCurve (h : IsPlaneCurve J O a u) (hO : IsOpen O) : IsLocalCurve (fun x : SFT.Orbit.Tgt ι => 𝒜.A x.2) O (ambC Φ a u) := by
  refine ⟨h.smooth_amb 𝒜, fun z hz => ?_⟩
  rw [(h.hasFDerivAt 𝒜 hO hz).fderiv]
  change (fderiv ℝ a z Complex.I, tanMap E Φ (u z) (dQ E u z Complex.I)) = 𝒜.A (Φ (u z)) (fderiv ℝ a z 1, tanMap E Φ (u z) (dQ E u z 1))
  rw [𝒜.ext_A, ← h.holo z hz]

end IsPlaneCurve

/-- **A solution in the ambient space with values in `ℝ × Q` is a holomorphic map.** -/
theorem isPlaneCurve_of_ambient [CompactSpace Q] (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (hu : ContDiffOn ℝ ∞ (fun z => Φ (u z)) O)
    (h : ∀ z ∈ O, fderiv ℝ (ambC Φ a u) z Complex.I = 𝒜.A (Φ (u z)) (fderiv ℝ (ambC Φ a u) z 1)) : IsPlaneCurve J O a u := by
  have : Nonempty Q := ⟨u 0⟩
  obtain ⟨O₁, π, hO₁, h1, h2, h3⟩ := exists_open_retraction 𝒜.emb
  have hus : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u O := (h3.comp hu.contMDiffOn fun z _ => h1 (u z)).congr fun z _ => (h2 (u z)).symm
  refine ⟨ha, hus, fun z hz => ?_⟩
  have h4 := h z hz
  rw [(hasFDerivAt_ambC 𝒜 ((ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) ((hus.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))).fderiv] at h4
  change (fderiv ℝ a z Complex.I, tanMap E Φ (u z) (dQ E u z Complex.I)) = 𝒜.A (Φ (u z)) (fderiv ℝ a z 1, tanMap E Φ (u z) (dQ E u z 1)) at h4
  rw [𝒜.ext_A] at h4
  have h5 : fderiv ℝ a z Complex.I = (J.Jtilde (u z) (fderiv ℝ a z 1, dQ E u z 1)).1 := congrArg Prod.fst h4
  have h6 : tanMap E Φ (u z) (dQ E u z Complex.I) = tanMap E Φ (u z) (J.Jtilde (u z) (fderiv ℝ a z 1, dQ E u z 1)).2 := congrArg Prod.snd h4
  exact Prod.ext h5 (𝒜.injective_tan _ h6)

end Ambient

/-! ## Holomorphic charts of a surface -/

section Chart

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {a : M → ℝ} {u : M → Q}

/-- **A holomorphic map from a surface, read in a holomorphic chart.** -/
theorem CylHol.isPlaneCurve {φ : OpenPartialHomeomorph M ℂ} (hφ : HolChart k φ) {O : Set ℂ} (hO : O ⊆ φ.target) (h : ∀ z ∈ O, CylHol J.Jtilde k a u (φ.symm z)) :
    IsPlaneCurve J O (fun z => a (φ.symm z)) fun z => u (φ.symm z) := by
  refine ⟨fun z hz => ?_, fun z hz => ((h z hz).smooth_u.comp z (hφ.smooth_symm z (hO hz))).contMDiffWithinAt, fun z hz => ?_⟩
  · exact (contMDiffAt_iff_contDiffAt.1 ((h z hz).smooth_a.comp z (hφ.smooth_symm z (hO hz)))).contDiffWithinAt
  set y := φ.symm z with hy
  have hys : y ∈ φ.source := φ.map_target (hO hz)
  have hyz : φ y = z := φ.right_inv (hO hz)
  obtain ⟨T, hT⟩ : ∃ T : E2 →L[ℝ] E, T = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z (dci φ y) := by
    rw [dci, hyz]
    exact ((hφ.smooth_symm z (hO hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y T := hT ▸ ((h z hz).smooth_u.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : dQ E (fun z => u (φ.symm z)) z = T.comp (dci φ y) := (h2.comp z h1).mfderiv
  have h5 : HasFDerivAt (fun z => a (φ.symm z)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y : E2 →L[ℝ] ℝ).comp (dci φ y)) z :=
    (((h z hz).smooth_a.mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1).hasFDerivAt
  have h6 : ∀ v, (fderiv ℝ (fun z => a (φ.symm z)) z v, dQ E (fun z => u (φ.symm z)) z v) = tmapM (E := E) a u y (dci φ y v) := fun v => by
    have h8 : fderiv ℝ (fun z => a (φ.symm z)) z = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y : E2 →L[ℝ] ℝ).comp (dci φ y) := HasFDerivAt.fderiv h5
    rw [h8, h4, tmapM, ← hT]; rfl
  have h7 : dci φ y Complex.I = k.J y (dci φ y 1) := by
    have := hφ.dci_I hys (w := 1)
    rwa [mul_one] at this
  rw [h6, h6, h7]
  exact (h z hz).holo _

end Chart

/-! ## The density of `u^*ω` in an ambient vector space -/

section Extension

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Φ : Q → V}

/-- **The form `ω` as a field of bilinear forms on the ambient space**, continuous at the points of `Q`. -/
theorem exists_om_ext [Nonempty Q] (hΦ : IsProperEmbedding E Φ) : ∃ B : V → V →L[ℝ] V →L[ℝ] ℝ, (∀ q, ContinuousAt B (Φ q)) ∧
    ∀ q (v w : E), B (Φ q) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q : E →L[ℝ] V) v) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q : E →L[ℝ] V) w) = H.om q ![v, w] := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hΦ
  have hπ : ∀ q, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π (Φ q) := fun q => a3.contMDiffAt (hO.mem_nhds (a1 q))
  have hinv : ∀ q (v : E), (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (Φ q) : V →L[ℝ] E) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ q : E →L[ℝ] V) v) = v := fun q v => by
    have b3 := ((hπ q).mdifferentiableAt (by simp)).hasMFDerivAt.comp q ((hΦ.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt
    have b4 : π ∘ Φ = id := funext a2
    rw [b4] at b3
    exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique b3 (hasMFDerivAt_id q))
  refine ⟨fun y => twoL V (pullV π H.om y), fun q => (twoL V).continuous.continuousAt.comp (contDiffAt_pullV H.smooth_om (hπ q)).continuousAt, fun q v w => ?_⟩
  refine (twoL_apply _ _ _).trans ((pullV_two _ _ _ _ _).trans ?_)
  rw [a2]
  exact congrArg₂ (fun x y : E => H.om q ![x, y]) (hinv q v) (hinv q w)

theorem fderiv_emb (hΦ : IsProperEmbedding E Φ) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) (v : ℂ) : fderiv ℝ (fun z => Φ (u z)) z v = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (u z) : E →L[ℝ] V) (dQ E u z v) := by
  have h : HasFDerivAt (fun z => Φ (u z)) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (u z) : E →L[ℝ] V).comp (dQ E u z)) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 (((hΦ.contMDiff (u z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hu.hasMFDerivAt)
  have h' : fderiv ℝ (fun z => Φ (u z)) z = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (u z) : E →L[ℝ] V).comp (dQ E u z) := HasFDerivAt.fderiv h
  rw [h']; rfl

/-- **The density of `u^*ω` is continuous** where `u` is smooth. -/
theorem continuousOn_omDens [CompactSpace Q] (hO : IsOpen O) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u O) : ContinuousOn (omDens H u) O := by
  have : Nonempty Q := ⟨u 0⟩
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨B, hB, hB'⟩ := exists_om_ext (H := H) hΦ
  have h1 : ContDiffOn ℝ ∞ (fun z => Φ (u z)) O := (hΦ.contMDiff.comp_contMDiffOn hu).contDiffOn
  have h2 : ∀ v, ContinuousOn (fun z => fderiv ℝ (fun z => Φ (u z)) z v) O := fun v => (h1.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have h3 : ContinuousOn (fun z => B (Φ (u z)) (fderiv ℝ (fun z => Φ (u z)) z 1) (fderiv ℝ (fun z => Φ (u z)) z Complex.I)) O := by
    refine ContinuousOn.clm_apply (ContinuousOn.clm_apply (fun z hz => ?_) (h2 1)) (h2 Complex.I)
    exact (hB (u z)).comp_continuousWithinAt (f := fun z => Φ (u z)) (h1.continuousOn z hz)
  refine h3.congr fun z hz => ?_
  have hd := (hu.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
  simp only [fderiv_emb hΦ hd]
  exact (hB' _ _ _).symm

end Extension

end SFT

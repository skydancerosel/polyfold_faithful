import GWMemoir.General.OrientationStabilizationSlices

/-!
# The tangent map of the change of the stabilization

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11: Theorem 5.63, Proposition 5.68; §2.1.

Two good families which contain the same stable map without nodes have tangent spaces `T`, `T'` with different
finite-dimensional parts.  The tangent map `A : T → T'` of the transition relates tangent vectors which describe the same
variation of the map up to a vector field on the surface.

* `StabSlice.Tangent`: a tangent space with its finite-dimensional part, its values and its complex structure;
* `StabSlice.Tangent.read`, `StabSlice.Tangent.cread`: the finite-dimensional part with the values at further points; the
  complex structure is complex linear for `cread`;
* **`exists_stabilizationChange`**: `A` is complex linear on the kernel of `cread`, and induces on the quotients an isomorphism
  which preserves the orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

/-- The smooth points of the kernel of a map to a finite-dimensional space are dense in it. -/
lemma mem_closure_ker {T U : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [ContinuousSMul ℝ T] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (ρ : T →L[ℝ] U)
    {D : Submodule ℝ T} (hD : Dense (D : Set T)) (hs : ∀ u, ∃ x ∈ D, ρ x = u) {x : T} (hx : ρ x = 0) :
    x ∈ closure {y | y ∈ D ∧ ρ y = 0} := by
  let ρD : D →ₗ[ℝ] U := (ρ : T →ₗ[ℝ] U) ∘ₗ D.subtype
  obtain ⟨σ, hσ⟩ := ρD.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun u =>
    let ⟨x, h1, h2⟩ := hs u; ⟨⟨x, h1⟩, h2⟩)
  let τ : U →L[ℝ] T := LinearMap.toContinuousLinearMap (D.subtype ∘ₗ σ)
  have h1 : ∀ u, ρ (τ u) = u := fun u => congrArg (fun L : U →ₗ[ℝ] U => L u) hσ
  let θ : T → T := fun y => y - τ (ρ y)
  have hθ : Continuous θ := continuous_id.sub (τ.continuous.comp ρ.continuous)
  have h2 : θ x = x := by change x - τ (ρ x) = x; rw [hx, map_zero, sub_zero]
  rw [← h2]
  refine closure_mono ?_ (image_closure_subset_closure_image hθ ⟨x, hD x, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨D.sub_mem hy (σ (ρ y)).2, by change ρ (y - τ (ρ y)) = 0; rw [map_sub, h1, sub_self]⟩

variable {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S}
  {M : Set X.S} {w : X.S → Q} {J : AlmostComplexStructure E Q}
  {M' : Set X'.S} {w' : X'.S → Q}

/-- **A tangent space with a slice**: the finite-dimensional part `fd`, the values `val x y ∈ T_{w(y)}Q`, and the complex
structure `JT`, which is `J` on the values if `fd = 0`, and has the form `(x - σ fd x) ↦ JT (x - σ fd x)` plus a complex
structure of the finite-dimensional part. -/
structure StabSlice.Tangent (s : StabSlice X k M w J) (T : Type*) [AddCommGroup T] [Module ℝ T]
    [TopologicalSpace T] where
  fd : T →L[ℝ] s.V × (∀ i, ↥(s.H i))
  val : T →ₗ[ℝ] (X.S → E)
  continuous_val : ∀ y, Continuous fun x => val x y
  val_pt : ∀ x i, val x (s.pt i) = s.ex i ((fd x).2 i)
  /-- the smooth vectors -/
  smooth : Submodule ℝ T
  dense : Dense (smooth : Set T)
  JT : T →L[ℝ] T
  JT_sq : ∀ x, JT (JT x) = -x
  JT_smooth : ∀ x ∈ smooth, JT x ∈ smooth
  fd_JT : ∀ x, fd (JT x) = prodJ s.JV (piJ s.JH) (fd x)
  val_JT : ∀ x, fd x = 0 → ∀ y, val (JT x) y = J.J (w y) (val x y)
  eq_zero : ∀ x, fd x = 0 → (∀ y, val x y = 0) → x = 0
  σ : (s.V × (∀ i, ↥(s.H i))) →ₗ[ℝ] T
  fd_σ : ∀ u, fd (σ u) = u
  JT_σ : ∀ u, JT (σ u) = σ (prodJ s.JV (piJ s.JH) u)
  /-- the values at further points are arbitrary -/
  exists_val : ∀ {ι₀ : Type} [Fintype ι₀] (pt₀ : ι₀ → X.S), Injective pt₀ → (∀ j, pt₀ j ∉ range s.pt) →
    ∀ u (b : ι₀ → E), ∃ x ∈ smooth, fd x = u ∧ ∀ j, val x (pt₀ j) = b j

namespace StabSlice.Tangent

variable {s : StabSlice X k M w J} {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  (t : s.Tangent T) {ι₀ : Type} [Fintype ι₀] (pt₀ : ι₀ → X.S)

/-- The finite-dimensional part with the values at further points. -/
def read : T →ₗ[ℝ] s.Fin pt₀ :=
  let f : T →ₗ[ℝ] s.V × (∀ i, ↥(s.H i)) := t.fd.toLinearMap
  (LinearMap.fst ℝ _ _ ∘ₗ f).prod ((LinearMap.snd ℝ _ _ ∘ₗ f).prod
    (LinearMap.pi fun j => LinearMap.proj (pt₀ j) ∘ₗ t.val))

lemma read_apply (x : T) : t.read pt₀ x = ((t.fd x).1, (t.fd x).2, fun j => t.val x (pt₀ j)) := rfl

lemma read_eq_zero {x : T} : t.read pt₀ x = 0 ↔ t.fd x = 0 ∧ ∀ j, t.val x (pt₀ j) = 0 := by
  rw [read_apply]
  constructor
  · intro h
    exact ⟨Prod.ext (congrArg (fun p : s.Fin pt₀ => p.1) h) (congrArg (fun p : s.Fin pt₀ => p.2.1) h),
      fun j => congrFun (congrArg (fun p : s.Fin pt₀ => p.2.2) h) j⟩
  · rintro ⟨h1, h2⟩
    rw [h1]; exact Prod.ext rfl (Prod.ext rfl (funext h2))

lemma continuous_read : Continuous (t.read pt₀) :=
  (continuous_fst.comp t.fd.continuous).prodMk ((continuous_snd.comp t.fd.continuous).prodMk
    (continuous_pi fun j => t.continuous_val (pt₀ j)))

/-- The shear `(u, b) ↦ (u, b - (σ u)(z_j))`. -/
def shear : s.Fin pt₀ ≃ₗ[ℝ] s.Fin pt₀ :=
  let l : (s.V × (∀ i, ↥(s.H i))) →ₗ[ℝ] (ι₀ → E) := -(LinearMap.pi fun j => LinearMap.proj (pt₀ j) ∘ₗ t.val) ∘ₗ t.σ
  ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans (shearRight l)).trans (LinearEquiv.prodAssoc ℝ _ _ _)

lemma shear_apply (u : s.Fin pt₀) :
    t.shear pt₀ u = (u.1, u.2.1, fun j => u.2.2 j - t.val (t.σ (u.1, u.2.1)) (pt₀ j)) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  change u.2.2 j + -(t.val (t.σ (u.1, u.2.1)) (pt₀ j)) = _
  exact (sub_eq_add_neg _ _).symm

lemma preservesRay_shear : PreservesRay (s.finJ_sq pt₀) (s.finJ_sq pt₀) (t.shear pt₀) := by
  have hb := piJ_sq fun j => GoodData.almostComplex_sq J (w (pt₀ j))
  have h2 := prodJ_sq (prodJ_sq s.JV_sq (piJ_sq s.JH_sq)) hb
  exact ((PreservesRay.of_linear (s.finJ_sq pt₀) h2 _ fun _ => rfl).trans
    (preservesRay_shearRight (hJ := prodJ_sq s.JV_sq (piJ_sq s.JH_sq)) (hI := hb) _)).trans
      (PreservesRay.of_linear h2 (s.finJ_sq pt₀) _ fun _ => rfl)

/-- **The reading for which the complex structure `JT` is complex linear.** -/
def cread : T →ₗ[ℝ] s.Fin pt₀ := (t.shear pt₀ : s.Fin pt₀ →ₗ[ℝ] s.Fin pt₀) ∘ₗ t.read pt₀

lemma cread_apply (x : T) : t.cread pt₀ x =
    ((t.fd x).1, (t.fd x).2, fun j => t.val (x - t.σ (t.fd x)) (pt₀ j)) := by
  refine (t.shear_apply pt₀ _).trans (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
  rw [map_sub]; rfl

lemma cread_eq_zero {x : T} : t.cread pt₀ x = 0 ↔ t.read pt₀ x = 0 := (t.shear pt₀).map_eq_zero_iff

theorem cread_JT (x : T) : t.cread pt₀ (t.JT x) = s.finJ pt₀ (t.cread pt₀ x) := by
  rw [cread_apply, cread_apply]
  have h1 : t.fd (x - t.σ (t.fd x)) = 0 := by rw [map_sub, t.fd_σ, sub_self]
  have h2 : t.JT x - t.σ (t.fd (t.JT x)) = t.JT (x - t.σ (t.fd x)) := by rw [map_sub, t.JT_σ, t.fd_JT]
  rw [h2, t.fd_JT]
  exact Prod.ext rfl (Prod.ext rfl (funext fun j => t.val_JT _ h1 _))

lemma exists_smooth_read (hpt : Injective pt₀) (hoff : ∀ j, pt₀ j ∉ range s.pt) (u : s.Fin pt₀) :
    ∃ x ∈ t.smooth, t.read pt₀ x = u := by
  obtain ⟨x, h1, h2, h3⟩ := t.exists_val pt₀ hpt hoff (u.1, u.2.1) u.2.2
  refine ⟨x, h1, ?_⟩
  rw [read_apply, h2]
  exact Prod.ext rfl (Prod.ext rfl (funext h3))

lemma exists_smooth_cread (hpt : Injective pt₀) (hoff : ∀ j, pt₀ j ∉ range s.pt) (u : s.Fin pt₀) :
    ∃ x ∈ t.smooth, t.cread pt₀ x = u := by
  obtain ⟨x, h1, h2⟩ := t.exists_smooth_read pt₀ hpt hoff ((t.shear pt₀).symm u)
  exact ⟨x, h1, by change t.shear pt₀ (t.read pt₀ x) = u; rw [h2, LinearEquiv.apply_symm_apply]⟩

end StabSlice.Tangent

section Change

variable {s : StabSlice X k M w J} {s' : StabSlice X' k' M' w' J}
  {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X'.S ∞} (hg : IsHolDiffeo g k k')
  {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul ℝ T]
  {T' : Type*} [AddCommGroup T'] [Module ℝ T'] [TopologicalSpace T'] [T2Space T']
  (t : s.Tangent T) (t' : s'.Tangent T')

open StabSlice

/-- **The tangent map of the change of the stabilization** (Theorem 5.63, Proposition 5.68): let `A : T → T'` be an
isomorphism for which `A x` is related to `x` for all smooth `x`.  Then `A` is complex linear on the vectors with `fd = 0`
and value `0` at the points of `g⁻¹(Σ')`, and induces on the finite-dimensional quotients an isomorphism which preserves
the orientations. -/
theorem exists_stabilizationChange (hM : M.Finite) (hMM : ∀ y, g y ∈ M' ↔ y ∈ M)
    (h0 : ∀ ξ : vfSub X, (∀ x ∈ M ∪ range s.pt, ξ.1 x = 0) → dbarL k ξ = 0 → ξ = 0)
    (h0' : ∀ ξ : vfSub X', (∀ x ∈ M' ∪ range s'.pt, ξ.1 x = 0) → dbarL k' ξ = 0 → ξ = 0)
    (hw : ∀ y, w' (g y) = w y) (hwd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) w' y) (A : T ≃L[ℝ] T')
    (hA : ∀ x ∈ t.smooth, IsRelated hg (t.fd x).1 (t.val x) (t'.fd (A x)).1 (t'.val (A x))) :
    (∀ x, t.cread (s.addPt s' g) x = 0 → A (t.JT x) = t'.JT (A x)) ∧
    ∃ K : s.Fin (s.addPt s' g) ≃ₗ[ℝ] s'.Fin (s.addPt' s' g),
      PreservesRay (s.finJ_sq _) (s'.finJ_sq _) K ∧
      ∀ x, t'.cread (s.addPt' s' g) (A x) = K (t.cread (s.addPt s' g) x) := by
  have hp : Injective (s.addPt s' g) := fun i j h => Subtype.ext (s'.pt_inj (g.symm.injective h))
  have hp' : Injective (s.addPt' s' g) := fun i j h => Subtype.ext (s.pt_inj (g.injective h))
  have hoff : ∀ i, s.addPt s' g i ∉ range s.pt := fun i => i.2
  have hoff' : ∀ i, s.addPt' s' g i ∉ range s'.pt := fun i => i.2
  set pt₀ := s.addPt s' g
  set pt₀' := s.addPt' s' g
  obtain ⟨W, i1, i2, i3, JW, hJW, Φ, Φ', hΦ, hΦ', hN, hR⟩ := change_aux (s := s) (s' := s') (g := g) hg hM hMM h0 h0' hw hwd
  have hrel : ∀ x ∈ t.smooth, ∃ ξ ∈ vfZero X M,
      Φ (t.read pt₀ x, (fun i => ξ.1 (s.pt i)), fun i => ξ.1 (pt₀ i)) = Φ' (t'.read pt₀' (A x), 0) ∧
        (∀ y, t'.val (A x) (g y) = t.val x y + (dAt w y : E2 →L[ℝ] E) (ξ.1 y)) ∧
        s'.κ (t'.fd (A x)).1 = Omega01.push hg (s.κ (t.fd x).1 + dbarL k ξ) := fun x hx =>
    hR (t.read pt₀ x) (t'.read pt₀' (A x)) _ _ (hA x hx) (t.val_pt x) (fun _ => rfl) (t'.val_pt _) fun _ => rfl
  -- the smooth vectors of the kernel
  have hzero : ∀ x ∈ t.smooth, t.read pt₀ x = 0 → t'.read pt₀' (A x) = 0 ∧
      ∀ y, t'.val (A x) (g y) = t.val x y := fun x hx h => by
    obtain ⟨ξ, hξ, h1, h2, h3⟩ := hrel x hx
    rw [h, hN] at h1
    have h4 := Φ'.injective h1
    have h5 : t'.read pt₀' (A x) = 0 := (congrArg Prod.fst h4).symm
    have h6 := congrArg Prod.snd h4
    rw [((t.read_eq_zero pt₀).1 h).1, ((t'.read_eq_zero pt₀').1 h5).1] at h3
    change s'.κ 0 = Omega01.push hg (s.κ 0 + _) at h3
    rw [map_zero, map_zero, zero_add] at h3
    have h7 : dbarL k ξ = 0 := by
      refine Omega01.ext fun y v => ?_
      have h8 := congrArg (fun B : Omega01 k' => B.val (g y) (dg g y v)) h3
      change (0 : E2) = dg g (g.symm (g y)) ((dbarL k ξ).val (g.symm (g y)) (dg g.symm (g y) (dg g y v))) at h8
      rw [dg_symm_dg, g.symm_apply_apply] at h8
      have h9 := dg_symm_dg g y ((dbarL k ξ).val y v)
      rw [← h8, map_zero] at h9
      exact h9.symm
    have h8 : ξ = 0 := h0 ξ (by
      rintro y (hy | ⟨i, rfl⟩)
      · exact hξ y hy
      · exact congrFun (congrArg Prod.fst h6) i) h7
    refine ⟨h5, fun y => ?_⟩
    rw [h2, h8]
    change _ + (dAt w y : E2 →L[ℝ] E) 0 = _
    rw [map_zero, add_zero]
  have hcl : ∀ x, t.read pt₀ x = 0 → x ∈ closure {y | y ∈ t.smooth ∧ t.read pt₀ y = 0} := fun x hx =>
    mem_closure_ker ⟨t.read pt₀, t.continuous_read pt₀⟩ t.dense (t.exists_smooth_read pt₀ hp hoff) hx
  have hker : ∀ x, t.read pt₀ x = 0 → t'.read pt₀' (A x) = 0 := fun x hx => by
    have h1 : IsClosed {y : T | t'.read pt₀' (A y) = 0} :=
      isClosed_eq ((t'.continuous_read pt₀').comp A.continuous) continuous_const
    exact closure_minimal (fun y hy => (hzero y hy.1 hy.2).1) h1 (hcl x hx)
  refine ⟨fun x hx => ?_, ?_⟩
  · have h1 : IsClosed {y : T | A (t.JT y) = t'.JT (A y)} :=
      isClosed_eq (A.continuous.comp t.JT.continuous) (t'.JT.continuous.comp A.continuous)
    refine closure_minimal (fun y hy => ?_) h1 (hcl x ((t.cread_eq_zero pt₀).1 hx))
    obtain ⟨hy1, hy2⟩ := hy
    have b1 := ((t.read_eq_zero pt₀).1 hy2).1
    have hJ : t.read pt₀ (t.JT y) = 0 := by
      refine (t.read_eq_zero pt₀).2 ⟨by rw [t.fd_JT, b1, map_zero], fun j => ?_⟩
      rw [t.val_JT y b1, ((t.read_eq_zero pt₀).1 hy2).2, map_zero]
    obtain ⟨c1, c2⟩ := hzero y hy1 hy2
    obtain ⟨d1, d2⟩ := hzero _ (t.JT_smooth y hy1) hJ
    have e1 := ((t'.read_eq_zero pt₀').1 c1).1
    refine sub_eq_zero.1 (t'.eq_zero _ ?_ fun y' => ?_)
    · rw [map_sub, ((t'.read_eq_zero pt₀').1 d1).1, t'.fd_JT, e1, map_zero, sub_zero]
    · obtain ⟨z, rfl⟩ : ∃ z, g z = y' := ⟨g.symm y', g.apply_symm_apply y'⟩
      rw [map_sub, Pi.sub_apply, d2, t'.val_JT _ e1, c2, t.val_JT y b1, hw, sub_self]
  · -- the induced isomorphism
    have hs : Surjective (t.read pt₀) := fun u => let ⟨x, _, h⟩ := t.exists_smooth_read pt₀ hp hoff u; ⟨x, h⟩
    have hs' : Surjective (t'.read pt₀') := fun u => let ⟨x, _, h⟩ := t'.exists_smooth_read pt₀' hp' hoff' u; ⟨x, h⟩
    obtain ⟨σ, hσ⟩ := (t.read pt₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
    have hσ' : ∀ u, t.read pt₀ (σ u) = u := fun u => congrArg (fun L : Module.End ℝ (s.Fin pt₀) => L u) hσ
    let K₀ : s.Fin pt₀ →ₗ[ℝ] s'.Fin pt₀' := t'.read pt₀' ∘ₗ ((A : T →L[ℝ] T') : T →ₗ[ℝ] T') ∘ₗ σ
    have hK₀ : ∀ x, t'.read pt₀' (A x) = K₀ (t.read pt₀ x) := fun x => by
      have := hker (x - σ (t.read pt₀ x)) (by rw [map_sub, hσ', sub_self])
      rw [map_sub, map_sub] at this
      exact sub_eq_zero.1 this
    have hKs : Surjective K₀ := fun u => by
      obtain ⟨x', rfl⟩ := hs' u
      exact ⟨t.read pt₀ (A.symm x'), by rw [← hK₀, A.apply_symm_apply]⟩
    have hd : finrank ℝ (s.Fin pt₀) = finrank ℝ (s'.Fin pt₀') := by
      have := (Φ.trans Φ'.symm).finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod (M := s'.Fin pt₀')] at this
      exact Nat.add_right_cancel this
    let K : s.Fin pt₀ ≃ₗ[ℝ] s'.Fin pt₀' := LinearEquiv.ofBijective K₀
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hKs, hKs⟩
    have hK : PreservesRay (s.finJ_sq pt₀) (s'.finJ_sq pt₀') K := by
      have hI := tanJ_sq (k := k) (s.addPt s' g) s.pt
      refine PreservesRay.of_slices hΦ hΦ' (g := LinearEquiv.refl ℝ _)
        (PreservesRay.of_linear hI hI (LinearEquiv.refl ℝ _) fun _ => rfl) hN
        fun u => ?_
      obtain ⟨x, hx, rfl⟩ := t.exists_smooth_read pt₀ hp hoff u
      obtain ⟨ξ, -, h1, -⟩ := hrel x hx
      refine ⟨-((fun i => ξ.1 (s.pt i)), fun i => ξ.1 (pt₀ i)), ?_⟩
      change _ = Φ' (K₀ (t.read pt₀ x), _)
      rw [← hK₀]
      have e1 : ((t.read pt₀ x, 0) : s.Fin pt₀ × _) = (t.read pt₀ x, (fun i => ξ.1 (s.pt i)), fun i => ξ.1 (pt₀ i)) -
          (0, (fun i => ξ.1 (s.pt i)), fun i => ξ.1 (pt₀ i)) := by
        rw [Prod.mk_sub_mk, sub_zero, sub_self]
      rw [e1, map_sub, h1, hN, ← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
    refine ⟨((t.shear pt₀).symm.trans K).trans (t'.shear pt₀'),
      ((t.preservesRay_shear pt₀).symm.trans hK).trans (t'.preservesRay_shear pt₀'), fun x => ?_⟩
    change t'.shear pt₀' (t'.read pt₀' (A x)) = t'.shear pt₀' (K₀ ((t.shear pt₀).symm (t.shear pt₀ (t.read pt₀ x))))
    rw [LinearEquiv.symm_apply_apply, hK₀]

end Change

end GWMemoir.General

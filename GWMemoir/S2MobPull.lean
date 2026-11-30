import GWMemoir.S2MobMap

/-!
# A holomorphic centre of degree `1` and the pulled-back local addition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and p. 93,
for `sphere3` and `Q = S²` with the standard structure `jStd`.

A holomorphic automorphism `φ` of `(S², jStd)` with smooth inverse `ψ` (`HolAutS2`) pulls a local
addition `ex` back to the local addition

  `φ^*ex(q, v) = ψ(ex(φ q, dφ_q v))`  (**`HolAutS2.pull`**),

and the section `f_u` of (4.2) transforms by the bundle map `dφ`: for every centre `u`,

  `f^{ex}_{φ ∘ u}(dφ ∘ η) = dφ ∘ f^{φ^*ex}_u(η)`  (**`s2FuL_pull`**).

With `u = id` and the radial `ex`, the section at the centre `φ` is the section at `u = id` for
the local addition `φ^*ex`.  For a rotation `φ^*ex = ex` (`rotAut_pull_ex`), which recovers
`s2Fu_rot`; for the Möbius map `φ_l` (`mobAut`, not an isometry for `l ≠ 1`) the centre `φ_l` is
again a zero of the section (`s2Fu_mob_zero`).

* `s2FuL J L u η`: the section of (4.2) for an arbitrary local addition `L`, with
  `s2FuL J ncM_localAddition = s2Fu J` (`s2FuL_ncM`);
* `HolAutS2`, `HolAutS2.symm`, `HolAutS2.d`, `HolAutS2.dinv`, `mfderiv_comp_left`, `dinv_d`,
  `d_dinv`, `holo_inv`;
* `HolAutS2.pull` (a `LocalAddition`), `ex_pull`, `dex_pull`, `transport_pull`, `dbar_aut`,
  **`s2FuL_pull`**, `dbar_aut_eq_zero`, `s2Fu_aut_zero`;
* `rotAut`, `rotAut_pull_ex`; `mobAut`, `mobAut_ne_rotS`, **`s2Fu_mob_zero`**,
  **`s2Fu_mob_pull`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The section for an arbitrary local addition -/

/-- **The section at the centre `u`** (Memoir (4.2), p. 102) for a local addition `L` of `S²`:
`f_u(η)(y) = Γ(ex(u(y), η(y)), u(y))⁻¹ ∂̄_J(ex(u, η))(y)`. -/
def s2FuL (J : AlmostComplexStructure E2 S2) (L : LocalAddition E2 S2) (u : sphere3.S → S2)
    (η : Section E2 sphere3) : Form E2 sphere3 := fun y =>
  Ring.inverse (L.transport J (u y) (η y)) ∘L sphere3.dbar J (fun x => L.ex ⟨u x, η x⟩) y

/-- For the radial local addition, `s2FuL` is `s2Fu`. -/
theorem s2FuL_ncM (J : AlmostComplexStructure E2 S2) : s2FuL J ncM_localAddition = s2Fu J := rfl

/-! ## 2. Holomorphic automorphisms of `S²` -/

/-- **A holomorphic automorphism of `(S², jStd)`**: a smooth map `φ` with smooth inverse `ψ` and
`j(φ y) ∘ dφ_y = dφ_y ∘ j(y)`. -/
structure HolAutS2 where
  φ : S2 → S2
  ψ : S2 → S2
  smooth_φ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ
  smooth_ψ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ
  left : ∀ y, ψ (φ y) = y
  right : ∀ y, φ (ψ y) = y
  holo : ∀ y v, jStdMap (φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y v) =
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y (jStdMap y v)

/-- The chain rule for `g ∘ T`, `T` a linear isomorphism of `ℝ²`, with no differentiability
assumption on `g`. -/
theorem mfderiv_comp_linIso (g : E2 → S2) (T T' : E2 →L[ℝ] E2) (h : ∀ w, T' (T w) = w)
    (h' : ∀ w, T (T' w) = w) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ T) v =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (T v)).comp T := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (T v)
  · rw [mfderiv_comp v hg T.mdifferentiableAt, ContinuousLinearMap.mfderiv_eq]
    rfl
  · have hn : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ T) v := fun hd => hg (by
      have e : g = (g ∘ T) ∘ T' := funext fun w => by simp only [comp_apply, h']
      have hd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ T) (T' (T v)) := by rw [h]; exact hd
      rw [e]
      exact hd'.comp (T v) T'.mdifferentiableAt)
    rw [mfderiv_zero_of_not_mdifferentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt hg]
    ext w
    rfl

namespace HolAutS2

variable (Φ : HolAutS2)

/-- The tangent map `dφ_y`. -/
def d (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y

/-- **The chain rule for `φ ∘ g`**, with no differentiability assumption on `g`. -/
theorem mfderiv_comp_left {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] (g : M → S2)
    (x : M) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ.φ ∘ g) x = (Φ.d (g x)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x) := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x
  · exact mfderiv_comp x ((Φ.smooth_φ _).mdifferentiableAt (by simp)) hg
  · have hn : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Φ.φ ∘ g) x := fun h => hg (by
      have e : g = Φ.ψ ∘ (Φ.φ ∘ g) := funext fun y => (Φ.left (g y)).symm
      rw [e]
      exact ((Φ.smooth_ψ _).mdifferentiableAt (by simp)).comp x h)
    rw [mfderiv_zero_of_not_mdifferentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt hg]
    ext w
    change (0 : E2) = Φ.d (g x) 0
    rw [map_zero]

/-- `dψ_{φ y} ∘ dφ_y = id`. -/
theorem dψ_d (y : S2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (Φ.φ y) (Φ.d y v) = v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) y ((Φ.smooth_ψ _).mdifferentiableAt (by simp))
    ((Φ.smooth_φ y).mdifferentiableAt (by simp))
  have e : Φ.ψ ∘ Φ.φ = id := funext Φ.left
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

/-- `dφ_{ψ y} ∘ dψ_y = id`. -/
theorem d_dψ (y : S2) (v : E2) :
    Φ.d (Φ.ψ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ y v) = v := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, E2)) y ((Φ.smooth_φ _).mdifferentiableAt (by simp))
    ((Φ.smooth_ψ y).mdifferentiableAt (by simp))
  have e : Φ.φ ∘ Φ.ψ = id := funext Φ.right
  rw [e, mfderiv_id] at h
  exact (congrArg (fun L => L v) h).symm

/-- The inverse tangent map `dφ_y⁻¹ = dψ_{φ y}`. -/
def dinv (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (Φ.φ y)

theorem dinv_d (y : S2) (v : E2) : Φ.dinv y (Φ.d y v) = v := Φ.dψ_d y v

theorem d_dinv (y : S2) (v : E2) : Φ.d y (Φ.dinv y v) = v := by
  have h := Φ.d_dψ (Φ.φ y) v
  rwa [Φ.left] at h

/-- `j(y) ∘ dφ_y⁻¹ = dφ_y⁻¹ ∘ j(φ y)`. -/
theorem holo_inv (y : S2) (v : E2) :
    jStdMap y (Φ.dinv y v) = Φ.dinv y (jStdMap (Φ.φ y) v) := by
  have h := Φ.holo y (Φ.dinv y v)
  change jStdMap (Φ.φ y) (Φ.d y (Φ.dinv y v)) = Φ.d y (jStdMap y (Φ.dinv y v)) at h
  rw [Φ.d_dinv] at h
  rw [h, Φ.dinv_d]

/-- **The inverse automorphism** `(ψ, φ)`. -/
def symm : HolAutS2 where
  φ := Φ.ψ
  ψ := Φ.φ
  smooth_φ := Φ.smooth_ψ
  smooth_ψ := Φ.smooth_φ
  left := Φ.right
  right := Φ.left
  holo y v := by
    have h := Φ.holo_inv (Φ.ψ y) v
    unfold dinv at h
    rw [Φ.right] at h
    exact h

/-- `j(φ y) ∘ dφ_y = dφ_y ∘ j(y)`. -/
theorem holo_d (y : S2) (v : E2) : jStdMap (Φ.φ y) (Φ.d y v) = Φ.d y (jStdMap y v) :=
  Φ.holo y v

/-- `dφ_y` as a unit of `End(ℝ²)`, with inverse `dφ_y⁻¹`. -/
def dU (y : S2) : (E2 →L[ℝ] E2)ˣ where
  val := Φ.d y
  inv := Φ.dinv y
  val_inv := ContinuousLinearMap.ext fun v => Φ.d_dinv y v
  inv_val := ContinuousLinearMap.ext fun v => Φ.dinv_d y v

/-! ## 3. The pulled-back local addition -/

variable (L : LocalAddition E2 S2)

/-- The map `(q, v) ↦ ψ(ex(φ q, dφ_q v))`. -/
def pullEx (p : TangentBundle 𝓘(ℝ, E2) S2) : S2 := Φ.ψ (L.ex ⟨Φ.φ p.1, Φ.d p.1 p.2⟩)

lemma pullEx_eq : Φ.pullEx L = Φ.ψ ∘ L.ex ∘ tangentMap 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ := rfl

lemma continuous_tangentMap :
    Continuous (tangentMap 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ) :=
  (Φ.smooth_φ.contMDiff_tangentMap (m := ∞) (by simp)).continuous

/-- The fibre of the pulled-back domain is the preimage of the fibre under `dφ_q`. -/
lemma pull_fibre (q : S2) :
    {v : TangentSpace 𝓘(ℝ, E2) q | (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈
      tangentMap 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ ⁻¹' L.O} =
      (Φ.d q : E2 →ₗ[ℝ] E2) ⁻¹' {w : TangentSpace 𝓘(ℝ, E2) (Φ.φ q) |
        (⟨Φ.φ q, w⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ L.O} := rfl

/-- **The pulled-back local addition** `φ^*ex(q, v) = ψ(ex(φ q, dφ_q v))`, on the preimage of
the domain of `ex` under `Tφ`. -/
def pull : LocalAddition E2 S2 where
  O := tangentMap 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ ⁻¹' L.O
  isOpen := L.isOpen.preimage Φ.continuous_tangentMap
  zero_mem q := by
    change (⟨Φ.φ q, Φ.d q 0⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ L.O
    rw [map_zero]
    exact L.zero_mem _
  convex q := by
    rw [pull_fibre]
    exact (L.convex (Φ.φ q)).linear_preimage _
  ex := Φ.pullEx L
  smooth := by
    rw [pullEx_eq]
    exact Φ.smooth_ψ.comp_contMDiffOn (L.smooth.comp
      (Φ.smooth_φ.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffOn (fun _ h => h))
  ex_zero q := by
    change Φ.ψ (L.ex ⟨Φ.φ q, Φ.d q 0⟩) = q
    rw [map_zero]
    exact (congrArg Φ.ψ (L.ex_zero (Φ.φ q))).trans (Φ.left q)
  deriv_zero q := by
    have e : (fun v : E2 => Φ.pullEx L ⟨q, v⟩) =
        Φ.ψ ∘ ((fun w : E2 => L.ex ⟨Φ.φ q, w⟩) ∘ Φ.d q) := rfl
    have h1 := Φ.symm.mfderiv_comp_left ((fun w : E2 => L.ex ⟨Φ.φ q, w⟩) ∘ Φ.d q) (0 : E2)
    have h2 := mfderiv_comp_linIso (fun w : E2 => L.ex ⟨Φ.φ q, w⟩) (Φ.d q) (Φ.dinv q)
      (Φ.dinv_d q) (Φ.d_dinv q) 0
    rw [e]
    erw [h1, h2]
    refine ContinuousLinearMap.ext fun v => ?_
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (L.ex ⟨Φ.φ q, Φ.d q 0⟩)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun w : E2 => L.ex ⟨Φ.φ q, w⟩) (Φ.d q 0) (Φ.d q v)) = v
    rw [map_zero, L.deriv_zero, show L.ex ⟨Φ.φ q, (0 : E2)⟩ = Φ.φ q from L.ex_zero _]
    exact Φ.dψ_d q v
  embedding q := by
    let S := {v : TangentSpace 𝓘(ℝ, E2) q // (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈
      tangentMap 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ ⁻¹' L.O}
    let S' := {w : TangentSpace 𝓘(ℝ, E2) (Φ.φ q) //
      (⟨Φ.φ q, w⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ L.O}
    let g : S → S' := fun v => ⟨Φ.d q v.1, v.2⟩
    let h : S' → S := fun w => ⟨Φ.dinv q w.1, by
      change (⟨Φ.φ q, Φ.d q (Φ.dinv q w.1)⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ L.O
      exact (congrArg (fun z : E2 => (⟨Φ.φ q, z⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ L.O)
        (Φ.d_dinv q w.1)).mpr w.2⟩
    have hh : Continuous h := ((Φ.dinv q).continuous.comp continuous_subtype_val).subtype_mk _
    have hg' : Continuous g := ((Φ.d q).continuous.comp continuous_subtype_val).subtype_mk _
    have hg : Topology.IsEmbedding g :=
      (show LeftInverse h g from fun v => Subtype.ext (Φ.dinv_d q v.1)).isEmbedding hh hg'
    have hψ : Topology.IsEmbedding Φ.ψ :=
      (show LeftInverse Φ.φ Φ.ψ from Φ.right).isEmbedding Φ.smooth_φ.continuous
        Φ.smooth_ψ.continuous
    exact hψ.comp ((L.embedding (Φ.φ q)).comp hg)

@[simp] lemma pull_ex (q : S2) (v : E2) :
    (Φ.pull L).ex ⟨q, v⟩ = Φ.ψ (L.ex ⟨Φ.φ q, Φ.d q v⟩) := rfl

/-! ## 4. Equivariance -/

/-- `ex(φ q, dφ_q v) = φ(φ^*ex(q, v))`. -/
theorem ex_pull (q : S2) (v : E2) :
    L.ex ⟨Φ.φ q, Φ.d q v⟩ = Φ.φ ((Φ.pull L).ex ⟨q, v⟩) := by
  rw [pull_ex, Φ.right]

/-- `ex(φ q, w) = φ(φ^*ex(q, dφ_q⁻¹ w))`. -/
theorem ex_pull' (q : S2) :
    (fun w : E2 => L.ex ⟨Φ.φ q, w⟩) =
      Φ.φ ∘ (fun w : E2 => (Φ.pull L).ex ⟨q, w⟩) ∘ Φ.dinv q := by
  funext w
  have h := Φ.ex_pull L q (Φ.dinv q w)
  rw [Φ.d_dinv] at h
  exact h

/-- **The fibre derivative**: `d(ex_{φ p})(dφ_p v) = dφ ∘ d(φ^*ex_p)(v) ∘ dφ_p⁻¹`. -/
theorem dex_pull (p : S2) (v : E2) :
    L.dex (Φ.φ p) (Φ.d p v) =
      (Φ.d ((Φ.pull L).ex ⟨p, v⟩)).comp (((Φ.pull L).dex p v).comp (Φ.dinv p)) := by
  unfold LocalAddition.dex
  rw [Φ.ex_pull' L p, Φ.mfderiv_comp_left _ (Φ.d p v),
    mfderiv_comp_linIso _ (Φ.dinv p) (Φ.d p) (Φ.d_dinv p) (Φ.dinv_d p) (Φ.d p v)]
  simp only [Function.comp_apply]
  rw [Φ.dinv_d p v]
  rfl

/-- **The transport**: `Γ(φ p, dφ_p v) = dφ ∘ Γ^{φ^*ex}(p, v) ∘ dφ_p⁻¹`. -/
theorem transport_pull (p : S2) (v : E2) :
    L.transport jStd (Φ.φ p) (Φ.d p v) =
      (Φ.d ((Φ.pull L).ex ⟨p, v⟩)).comp
        (((Φ.pull L).transport jStd p v).comp (Φ.dinv p)) := by
  unfold LocalAddition.transport
  rw [Φ.ex_pull L, Φ.dex_pull L]
  refine ContinuousLinearMap.ext fun w => ?_
  change (1 / 2 : ℝ) • (Φ.d _ ((Φ.pull L).dex p v (Φ.dinv p w)) -
      jStdMap (Φ.φ ((Φ.pull L).ex ⟨p, v⟩)) (Φ.d _ ((Φ.pull L).dex p v
        (Φ.dinv p (jStdMap (Φ.φ p) w))))) =
    Φ.d _ ((1 / 2 : ℝ) • ((Φ.pull L).dex p v (Φ.dinv p w) -
      jStdMap ((Φ.pull L).ex ⟨p, v⟩) ((Φ.pull L).dex p v
        (jStdMap p (Φ.dinv p w)))))
  rw [← Φ.holo_inv, Φ.holo_d, map_smul, map_sub]

/-- `(dφ_q ∘ T ∘ dφ_p⁻¹)⁻¹ = dφ_p ∘ T⁻¹ ∘ dφ_q⁻¹`. -/
lemma inverse_aut (q p : S2) (T : E2 →L[ℝ] E2) :
    Ring.inverse ((Φ.d q).comp (T.comp (Φ.dinv p))) =
      (Φ.d p).comp ((Ring.inverse T).comp (Φ.dinv q)) := by
  have h := ring_inverse_units_mul (Φ.dU q) (Φ.dU p)⁻¹ T
  rw [inv_inv] at h
  exact h

/-- **`∂̄` is equivariant**: `∂̄(φ ∘ w) = dφ ∘ ∂̄ w`. -/
theorem dbar_aut (w : sphere3.S → S2) (y : sphere3.S) :
    sphere3.dbar jStd (Φ.φ ∘ w) y = (Φ.d (w y)).comp (sphere3.dbar jStd w y) := by
  have hT : sphere3.Tu (Φ.φ ∘ w) y = (Φ.d (w y)).comp (sphere3.Tu w y) :=
    Φ.mfderiv_comp_left w y
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [NodalSurface.dbar, hT]
  change (1 / 2 : ℝ) • (Φ.d (w y) (sphere3.Tu w y v) + jStdMap (Φ.φ (w y))
      (Φ.d (w y) (sphere3.Tu w y (sphere3.j.J y v)))) =
    Φ.d (w y) ((1 / 2 : ℝ) • (sphere3.Tu w y v + jStdMap (w y)
      (sphere3.Tu w y (sphere3.j.J y v))))
  rw [show jStdMap (Φ.φ (w y)) (Φ.d (w y) (sphere3.Tu w y (sphere3.j.J y v))) =
      Φ.d (w y) (jStdMap (w y) (sphere3.Tu w y (sphere3.j.J y v))) from Φ.holo _ _,
    ← map_add, ← map_smul]

/-- **The section at the centre `φ ∘ u`** (Memoir (4.2), p. 102): for every centre `u`,
`f^{ex}_{φ ∘ u}(dφ ∘ η) = dφ ∘ f^{φ^*ex}_u(η)`, with `J = jStd`. -/
theorem s2FuL_pull (u : sphere3.S → S2) (η : Section E2 sphere3) (y : sphere3.S) :
    s2FuL jStd L (Φ.φ ∘ u) (fun x => Φ.d (u x) (η x)) y =
      (Φ.d (u y)).comp (s2FuL jStd (Φ.pull L) u η y) := by
  have hw : (fun x : sphere3.S => L.ex ⟨(Φ.φ ∘ u) x, Φ.d (u x) (η x)⟩) =
      Φ.φ ∘ fun x : sphere3.S => (Φ.pull L).ex ⟨u x, η x⟩ :=
    funext fun x => Φ.ex_pull L (u x) (η x)
  simp only [s2FuL]
  rw [hw, Φ.dbar_aut]
  erw [Φ.transport_pull L, Φ.inverse_aut]
  refine ContinuousLinearMap.ext fun v => ?_
  change Φ.d (u y) (Ring.inverse ((Φ.pull L).transport jStd (u y) (η y))
      (Φ.dinv ((Φ.pull L).ex ⟨u y, η y⟩) (Φ.d ((Φ.pull L).ex ⟨u y, η y⟩) _))) =
    Φ.d (u y) (Ring.inverse ((Φ.pull L).transport jStd (u y) (η y)) _)
  rw [Φ.dinv_d]

/-- A holomorphic automorphism is a zero of `∂̄`: `∂̄ φ = 0`. -/
theorem dbar_eq_zero : sphere3.dbar jStd Φ.φ = 0 := by
  have h := Φ.dbar_aut ncMU
  funext y
  rw [show Φ.φ = Φ.φ ∘ ncMU from rfl, h, dbar_ncMU]
  exact ContinuousLinearMap.comp_zero _

/-- **The centre `φ` is a zero of the section**: `f_φ(0) = 0` (radial local addition). -/
theorem s2Fu_zero_eq : s2Fu jStd Φ.φ 0 = 0 := by
  exact (s2Fu_zero jStd Φ.φ).trans Φ.dbar_eq_zero

end HolAutS2

/-! ## 5. Rotations -/

/-- **A rotation as a holomorphic automorphism.** -/
def rotAut {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRot R) : HolAutS2 where
  φ := rotS R
  ψ := rotS R.symm
  smooth_φ := contMDiff_rotS R
  smooth_ψ := contMDiff_rotS R.symm
  left := rotS_symm_rotS R
  right := rotS_rotS_symm R
  holo := jStd_rot hR

/-- For a rotation the pulled-back radial local addition is the radial one: `ρ^*ex = ex`. -/
theorem rotAut_pull_ex {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRot R) :
    ((rotAut hR).pull ncM_localAddition).ex = ncM_localAddition.ex := by
  funext p
  rcases p with ⟨q, v⟩
  exact (congrArg (rotS R.symm) (ex_rot R q v)).trans (rotS_symm_rotS R _)

/-! ## 6. The Möbius map -/

variable {l : ℝ}

/-- **The Möbius map `φ_l` as a holomorphic automorphism**, with inverse `φ_{1/l}`. -/
def mobAut (hl : 0 < l) : HolAutS2 where
  φ := mobS hl
  ψ := mobS (inv_pos.2 hl)
  smooth_φ := contMDiff_mobS hl
  smooth_ψ := contMDiff_mobS (inv_pos.2 hl)
  left := mobS_mobS hl (inv_pos.2 hl) rfl
  right y := mobS_mobS (inv_pos.2 hl) hl (inv_inv l).symm y
  holo := jStd_mob hl

/-- For `l ≠ 1` the Möbius automorphism is not a rotation (nor any isometry). -/
theorem mobAut_ne_rotS (hl : 0 < l) (h1 : l ≠ 1) (R : E3 ≃ₗᵢ[ℝ] E3) :
    (mobAut hl).φ ≠ rotS R :=
  mobS_ne_rotS hl h1 R

/-- **The Möbius centre is a zero of the section**: `f_{φ_l}(0) = 0`. -/
theorem s2Fu_mob_zero (hl : 0 < l) : s2Fu jStd (mobS hl) 0 = 0 :=
  (mobAut hl).s2Fu_zero_eq

/-- **The section at the Möbius centre**: `f_{φ_l}(dφ_l ∘ η) = dφ_l ∘ f^{φ_l^*ex}_{id}(η)`, the
section at `u = id` for the pulled-back local addition. -/
theorem s2Fu_mob_pull (hl : 0 < l) (η : Section E2 sphere3) (y : sphere3.S) :
    s2Fu jStd (mobS hl) (fun x => mobD hl x (η x)) y =
      (mobD hl y).comp (s2FuL jStd ((mobAut hl).pull ncM_localAddition) ncMU η y) :=
  (mobAut hl).s2FuL_pull ncM_localAddition ncMU η y

end GWMemoir

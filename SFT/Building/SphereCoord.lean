import SFT.Building.PiecesNearWalkFix
import SFT.Building.TransitionPunctures
import SFT.Perturbation.DiscFieldGerm
import SFT.Perturbation.DecompositionForms
import GWMemoir.General.DomainFamilyFixedType

/-!
# The coordinate of a sphere with two punctures depends smoothly on the complex structure

Sources: Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorems 2.13 and 2.19 for a fixed nodal type; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1 (trivial cylinders).

Let `S` be a sphere, `a ≠ b` in `S`, and `j(t)` a family of complex structures, smooth near `t₀`, with `j(t₀) = j`. As `H¹(S, j, {a, b, c}) = 0` for a third point `c`, there are biholomorphic maps `F_t : (S, j(t)) → (S, j)` near the identity which fix `a`, `b`.

* `smoothFamilyAt_opens`: restriction of a smooth family of fields to an open set.
* **`exists_sphereIsoFam`**: these maps for a component of a surface, smooth in `(t, x)`, the identity on the other components. So `w ∘ F_t` is a coordinate for `j(t)`, if `w` is one for `j`.
* **`exists_sphereGerm`**: if `h` is a coordinate at `a` which is holomorphic for all `j(t)`, then `w ∘ F_t = h exp V(t, h)` near `a`, with `V` smooth in both variables and holomorphic in `h`; this includes the value at `a`.
* **`exists_family_cylCoord_cont`**, **`exists_family_cylCoord`**: the coordinates `φ_t`, `1/φ_t` of `(C, j(t))` with the two germs; the inverses are continuous in `(t, w)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {X : NodedSurface} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- On a sphere with three points the constant family of complex structures represents `H¹ = 0`. -/
theorem represents_sphere [ConnectedSpace X.S] (hs : SimplyConnectedSpace X.S) {Z : Set X.S} (hZ : Z.ncard = 3) (s : (Fin 0 → ℝ) →ₗ[ℝ] Omega01 X.conn.j) : Represents (X := X.conn) Z s where
  ker V hV h := by
    have h1 : V ∈ holFields X.j Z := ⟨hV, h⟩
    rw [X.holFields_eq_bot (finite_of_ncard_pos (by omega)) (by omega)] at h1
    exact h1
  inj e _ := Subsingleton.elim _ _
  surj A := by
    have := subsingleton_H1_of_sphere hs hZ
    have e : A - s 0 = A := by rw [map_zero, sub_zero]
    exact ⟨0, (congrArg (· ∈ imDbar X.conn.j Z) e).mpr (H1.mk_eq_zero.1 (Subsingleton.elim (H1.mk X.j Z A) 0))⟩

variable {j : T → AlmostComplexStructure E2 X.S} {t₀ : T}

theorem intertwines_of_holMapAt {m : ℕ} {A A' : NodalSurface m} {f : A.S → A'.S} {x : A.S} (h : HolMapAt A A' f x) : Intertwines A.j A'.j f x :=
  ⟨_, (h.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt, fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) h.holo⟩

/-- **The spheres `(S, j(t))` are isomorphic to `(S, j)`** by maps `F_t` which fix two given points and are smooth in `(t, x)`; the connected case. -/
theorem exists_sphereIso_conn [ConnectedSpace X.S] (hs : SimplyConnectedSpace X.S) {a b : X.S} (hab : a ≠ b) (h0 : j t₀ = X.j) (hJ : ∀ᶠ t in 𝓝 t₀, SmoothJ j t) :
    ∃ F : T → X.S → X.S, (∀ x, F t₀ x = x) ∧ ∀ᶠ t in 𝓝 t₀, Bijective (F t) ∧ (∀ x, Intertwines (j t) X.j (F t) x) ∧ F t a = a ∧ F t b = b ∧
      ∀ x, ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : T × X.S => F p.1 p.2) (t, x) := by
  obtain ⟨c, hcb, hca⟩ : ∃ c, c ≠ b ∧ c ≠ a := by
    have := neBot_nhdsNE_surface a
    have h1 : ∀ᶠ c in 𝓝[≠] a, c ≠ b := nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hab)
    have h2 : ∀ᶠ c in 𝓝[≠] a, c ≠ a := self_mem_nhdsWithin
    exact (h1.and h2).exists
  have hZ : ({a, b, c} : Set X.S).ncard = 3 := ncard_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩
  have hJ₀ : ∀ᶠ v in 𝓝 (0 : Fin 0 → ℝ), SmoothJ (fun _ : Fin 0 → ℝ => X.j) v := Eventually.of_forall fun v => smoothFamilyAt_const (smoothField_J X.j) v
  obtain ⟨U, hU, hU₀, ν, F, -, h2, h3⟩ := exists_isomorphisms_fixedType (X := X.conn) (Z := {a, b, c}) (J := fun _ : Fin 0 → ℝ => X.j) (finite_of_ncard_pos (s := ({a, b, c} : Set X.S)) (by omega)) hJ₀ (represents_sphere hs hZ _)
  have hU' : ∀ᶠ t in 𝓝 t₀, j t ∈ U := hJ.self_of_nhds.continuousAt.eventually (hU.mem_nhds (h0 ▸ hU₀))
  refine ⟨fun t => F (j t), fun x => (congrArg (fun k => F k x) h0).trans (h2 x), ?_⟩
  filter_upwards [hU', hJ] with t ht htJ
  obtain ⟨⟨H, k1, k2, -⟩, k4, -, -, k5⟩ := h3 _ ht
  have e : F (j t) = H := (funext k1).symm
  refine ⟨by rw [e]; exact H.bijective, fun x => ?_, k4 a (Or.inl rfl), k4 b (Or.inr (Or.inl rfl)), (k5 T j t rfl htJ).2⟩
  rw [e]
  exact intertwines_of_holMapAt (k2 x)

/-! ## 2. One component of a surface -/

/-- The restriction of a smooth family of fields to an open set. -/
theorem smoothFamilyAt_opens {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {U : TopologicalSpace.Opens S} {A : T → S → E2 →L[ℝ] E2} (h : General.SmoothFamilyAt A t₀) :
    General.SmoothFamilyAt (fun t (x : U) => A t x.1) t₀ := by
  intro x₀
  have h0 : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun z : T × U => inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A z.1) x₀.1 z.2.1) (t₀, x₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, T).prod 𝓘(ℝ, E2)) (t₀, x₀) (f := fun z : T × U => (z.1, z.2.1)) (h x₀.1)
      (contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (t₀, x₀) (contMDiff_subtype_val x₀) contMDiffAt_snd))
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd (p := (t₀, x₀))).eventually ((chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀))] with z hx
  obtain ⟨t, x⟩ := z
  have hx : x ∈ (chartAt E2 x₀).source := hx
  have hx' : x.1 ∈ (chartAt E2 x₀.1).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hx; exact hx
  change inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun x : U => A t x.1) x₀ x = inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (A t) x₀.1 x.1
  rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx, inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx' hx']
  have h1 : (tangentBundleCore 𝓘(ℝ, E2) U).coordChange (achart E2 x) (achart E2 x₀) x = (tangentBundleCore 𝓘(ℝ, E2) S).coordChange (achart E2 x.1) (achart E2 x₀.1) x.1 :=
    tangentCoordChange_opens (mem_chart_source E2 x)
  have h2 : (tangentBundleCore 𝓘(ℝ, E2) U).coordChange (achart E2 x₀) (achart E2 x) x = (tangentBundleCore 𝓘(ℝ, E2) S).coordChange (achart E2 x₀.1) (achart E2 x.1) x.1 :=
    tangentCoordChange_opens hx
  simp only [id, h1, h2]

/-- **The maps `F_t` on a component `C` which is a sphere.**  Let `j(t)` be a smooth family of complex structures with `j(t₀) = j`, and `a ≠ b` two points of `C`.  There are maps `F_t : S → S`, smooth in `(t, x)`, bijective, with `F_{t₀} = id`, the identity
off `C`, which fix `a` and `b` and are holomorphic from `j(t)` to `j` on `C`. -/
theorem exists_sphereIsoFam {a b : X.S} (hs : SimplyConnectedSpace (connectedComponent a)) (hb : b ∈ connectedComponent a) (hab : a ≠ b) (h0 : j t₀ = X.j) (hJ : ∀ᶠ t in 𝓝 t₀, SmoothJ j t) :
    ∃ F : T → X.S → X.S, (∀ x, F t₀ x = x) ∧ ∀ᶠ t in 𝓝 t₀, Bijective (F t) ∧ (∀ x ∈ connectedComponent a, F t x ∈ connectedComponent a ∧ Intertwines (j t) X.j (F t) x) ∧ (∀ x ∉ connectedComponent a, F t x = x) ∧ F t a = a ∧ F t b = b ∧
      ∀ x, ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : T × X.S => F p.1 p.2) (t, x) := by
  classical
  have : Nonempty X.S := ⟨a⟩
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 _
  let Y : NodalSurface 0 := X.conn
  let C : ConnectedComponents Y.S := ConnectedComponents.mk a
  have e0 : connectedComponent (Quotient.out C : Y.S) = connectedComponent a := ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hsc : SimplyConnectedSpace (connectedComponent (Quotient.out C : Y.S)) := e0 ▸ hs
  have hC : ∀ x : X.S, x ∈ connectedComponent a ↔ x ∈ compO Y C := fun x => by change _ ↔ x ∈ connectedComponent (Quotient.out C : Y.S); rw [e0]; exact Iff.rfl
  have : ConnectedSpace (NodedSurface.ofNodal (compX Y C)).S := inferInstanceAs (ConnectedSpace (compX Y C).S)
  let ι := compι Y C
  let a' : compO Y C := ⟨a, (hC a).1 mem_connectedComponent⟩
  let b' : compO Y C := ⟨b, (hC b).1 hb⟩
  obtain ⟨F, k1, k2⟩ := exists_sphereIso_conn (X := NodedSurface.ofNodal (compX Y C)) (j := fun t => opensACS (j t) (compO Y C)) (t₀ := t₀) hsc (a := a') (b := b') (fun h => hab (congrArg Subtype.val h))
    (by rw [h0]; rfl) (hJ.mono fun t ht => smoothFamilyAt_opens ht)
  let G : T → X.S → X.S := fun t x => if h : x ∈ compO Y C then (F t ⟨x, h⟩).1 else x
  have hG : ∀ t (y : compO Y C), G t y.1 = (F t y).1 := fun t y => dif_pos y.2
  have hG' : ∀ t x, x ∉ compO Y C → G t x = x := fun t x hx => dif_neg hx
  have hg : ∀ y : compO Y C, ι.g y.1 = y := fun y => ι.left y
  refine ⟨G, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ compO Y C
    · exact (hG t₀ ⟨x, hx⟩).trans (congrArg Subtype.val (k1 ⟨x, hx⟩))
    · exact hG' _ _ hx
  filter_upwards [k2] with t ht
  obtain ⟨m1, m2, m3, m4, m5⟩ := ht
  refine ⟨⟨fun x y hxy => ?_, fun x => ?_⟩, fun x hx => ?_, fun x hx => hG' t x fun h => hx ((hC x).2 h), (hG t a').trans (congrArg Subtype.val m3), (hG t b').trans (congrArg Subtype.val m4), fun x => ?_⟩
  · by_cases hx : x ∈ compO Y C <;> by_cases hy : y ∈ compO Y C
    · rw [hG t ⟨x, hx⟩, hG t ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (m1.1 (Subtype.ext hxy))
    · rw [hG t ⟨x, hx⟩, hG' t y hy] at hxy
      exact absurd (hxy ▸ (F t ⟨x, hx⟩).2) hy
    · rw [hG' t x hx, hG t ⟨y, hy⟩] at hxy
      exact absurd (hxy ▸ (F t ⟨y, hy⟩).2) hx
    · rwa [hG' t x hx, hG' t y hy] at hxy
  · by_cases hx : x ∈ compO Y C
    · obtain ⟨y, hy⟩ := m1.2 ⟨x, hx⟩
      exact ⟨y.1, (hG t y).trans (congrArg Subtype.val hy)⟩
    · exact ⟨x, hG' t x hx⟩
  · have hx' := (hC x).1 hx
    refine ⟨(hC _).2 (by rw [hG t ⟨x, hx'⟩]; exact (F t ⟨x, hx'⟩).2), ?_⟩
    -- `F_t = ι ∘ F'_t ∘ ι⁻¹` near `x`
    obtain ⟨L, n1, n2⟩ := m2 ⟨x, hx'⟩
    have e1 : G t =ᶠ[𝓝 x] fun x => ι.f (F t (ι.g x)) := by
      filter_upwards [(compO Y C).isOpen.mem_nhds hx'] with z hz
      rw [hg ⟨z, hz⟩]; exact hG t ⟨z, hz⟩
    have p1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι.g x (tf ι.g x) := ((ι.smooth_g ⟨x, hx'⟩).mdifferentiableAt (by simp)).hasMFDerivAt
    have p2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F t) (ι.g x) L := by rw [hg ⟨x, hx'⟩]; exact n1
    have p3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι.f (F t (ι.g x)) (tf ι.f (F t (ι.g x))) := ((ι.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    have p4 := (p3.comp x (p2.comp x p1)).congr_of_eventuallyEq e1
    refine ⟨_, p4, fun v => ?_⟩
    have q1 : tf ι.g x ((j t).J x v) = (j t).J x (tf ι.g x v) := (HolEmb.ofOpens (M := Y.S) (show AlmostComplexStructure E2 Y.S from j t) (compO Y C) ⟨Quotient.out C, mem_connectedComponent⟩).holo_g ⟨x, hx'⟩ v
    have q2 := n2 (tf ι.g x v)
    have q3 := ι.holo (F t ⟨x, hx'⟩) (L (tf ι.g x v))
    change tf ι.f (F t (ι.g x)) (L (tf ι.g x ((j t).J x v))) = X.j.J (G t x) (tf ι.f (F t (ι.g x)) (L (tf ι.g x v)))
    rw [q1, hg ⟨x, hx'⟩, hG t ⟨x, hx'⟩]
    exact (congrArg (tf ι.f (F t ⟨x, hx'⟩)) q2).trans q3
  · by_cases hx : x ∈ compO Y C
    · have e1 : (fun p : T × X.S => G p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => ι.f (F p.1 (ι.g p.2)) := by
        filter_upwards [(continuousAt_snd (p := (t, x))).eventually ((compO Y C).isOpen.mem_nhds hx)] with p hp
        rw [hg ⟨p.2, hp⟩]; exact hG p.1 ⟨p.2, hp⟩
      refine ContMDiffAt.congr_of_eventuallyEq ?_ e1
      let gX : X.S → compO Y C := ι.g
      let fX : compO Y C → X.S := ι.f
      have s0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ gX x := ι.smooth_g ⟨x, hx⟩
      have s1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fX (F t (gX x)) := ι.smooth _
      have c1 : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) ∞ (fun p : T × X.S => (p.1, gX p.2)) (t, x) :=
        contMDiffAt_fst.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := gX) (f := fun p : T × X.S => p.2) (t, x) s0 contMDiffAt_snd)
      have c2 : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : T × compO Y C => F p.1 p.2) (t, gX x) := m5 _
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fX) (f := fun p : T × X.S => F p.1 (gX p.2)) (t, x) s1 (ContMDiffAt.comp (I' := 𝓘(ℝ, T).prod 𝓘(ℝ, E2)) (g := fun p : T × compO Y C => F p.1 p.2) (f := fun p : T × X.S => (p.1, gX p.2)) (t, x) c2 c1)
    · refine ContMDiffAt.congr_of_eventuallyEq contMDiffAt_snd ?_
      have hcl : IsClosed (compO Y C : Set Y.S) := isClosed_connectedComponent
      filter_upwards [(continuousAt_snd (p := (t, x))).eventually (hcl.isOpen_compl.mem_nhds hx)] with p hp
      exact hG' p.1 p.2 hp

/-! ## 3. The germs at the punctures -/

/-- **The germ of the coordinate at a puncture**: `w ∘ F_t = h exp V(t, h)` near `a`, where `h` is a coordinate at `a` which is holomorphic for all `j(t)`. -/
theorem exists_sphereGerm {F : T → X.S → X.S} {a : X.S} (hF₀ : ∀ x, F t₀ x = x) {N : Set X.S} (hN : N ∈ 𝓝 a) (hF : ∀ᶠ t in 𝓝 t₀, (∀ x ∈ N, Intertwines (j t) X.j (F t) x) ∧ F t a = a ∧
      ∀ x, ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : T × X.S => F p.1 p.2) (t, x)) {h w : OpenPartialHomeomorph X.S ℂ} (hh : X.IsHolChart h a) (hw : X.IsHolChart w a)
    (hj : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ N, (j t).J x = X.j.J x) :
    ∃ V : T × ℂ → ℂ, IsHolFam V t₀ ∧ ∀ᶠ q : T × ℂ in 𝓝 (t₀, (0 : ℂ)), w (F q.1 (h.symm q.2)) = q.2 * Complex.exp (V q) := by
  have : Nonempty X.S := ⟨a⟩
  have hs0 : h.symm 0 = a := by rw [← hh.2.1]; exact h.left_inv hh.1
  have ts : Tendsto (fun q : T × ℂ => h.symm q.2) (𝓝 (t₀, 0)) (𝓝 a) := (tendsto_chart_symm hh).comp (continuous_snd.tendsto (t₀, (0 : ℂ)))
  have tF : Tendsto (fun q : T × ℂ => F q.1 (h.symm q.2)) (𝓝 (t₀, 0)) (𝓝 a) := by
    have h1 := (hF.self_of_nhds.2.2 a).continuousAt.tendsto
    simp only [hF₀] at h1
    exact h1.comp ((continuous_fst.tendsto (t₀, (0 : ℂ))).prodMk_nhds ts)
  have ht0 : ∀ᶠ q : T × ℂ in 𝓝 (t₀, (0 : ℂ)), q.2 ∈ h.target := (continuous_snd.tendsto (t₀, (0 : ℂ))).eventually (h.open_target.mem_nhds (hh.2.1 ▸ h.map_source hh.1))
  have fam : IsHolFam (fun q : T × ℂ => w (F q.1 (h.symm q.2))) t₀ := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_fst hF, tF.eventually (w.open_source.mem_nhds hw.1), ht0] with q a1 a2 a3
      have c0 : ContMDiffAt 𝓘(ℝ, T × ℂ) 𝓘(ℝ, T) ∞ (fun q : T × ℂ => q.1) q := contDiffAt_fst.contMDiffAt
      have c1 : ContMDiffAt 𝓘(ℝ, T × ℂ) 𝓘(ℝ, ℂ) ∞ (fun q : T × ℂ => q.2) q := contDiffAt_snd.contMDiffAt
      have c2 : ContMDiffAt 𝓘(ℝ, T × ℂ) 𝓘(ℝ, E2) ∞ (fun q : T × ℂ => h.symm q.2) q := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) q (hh.holChart.smooth_symm _ a3) c1
      have c3 : ContMDiffAt 𝓘(ℝ, T × ℂ) 𝓘(ℝ, E2) ∞ (fun q : T × ℂ => F q.1 (h.symm q.2)) q := ContMDiffAt.comp (I' := 𝓘(ℝ, T).prod 𝓘(ℝ, E2)) (g := fun p : T × X.S => F p.1 p.2) (f := fun q : T × ℂ => (q.1, h.symm q.2)) q (a1.2.2 (h.symm q.2)) (c0.prodMk c2)
      have c4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (w : X.S → ℂ) (F q.1 (h.symm q.2)) := hw.holChart.smooth _ a2
      exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := (w : X.S → ℂ)) (f := fun q : T × ℂ => F q.1 (h.symm q.2)) q c4 c3)
    · filter_upwards [eventually_fst hF, eventually_fst hj, tF.eventually (w.open_source.mem_nhds hw.1), ht0, ts.eventually hN] with q a1 a2 a3 a4 a5
      obtain ⟨L, b1, b2⟩ := a1.1 _ a5
      refine (read_holo (X := X.conn) (Y := X.conn) hw.holChart hh.holChart a4 b1.mdifferentiableAt a3 fun v => ?_).1
      have e1 : ∀ u : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F q.1) (h.symm q.2) u : E2) = L u := fun u => congrArg (fun L : E2 →L[ℝ] E2 => L u) b1.mfderiv
      have e2 : L (X.j.J (h.symm q.2) v) = X.j.J (F q.1 (h.symm q.2)) (L v) := (congrArg (fun A : E2 →L[ℝ] E2 => L (A v)) (a2 _ a5)).symm.trans (b2 v)
      exact (e1 _).trans (e2.trans (congrArg (X.j.J (F q.1 (h.symm q.2))) (e1 v)).symm)
  refine fam.exists_log (hF.mono fun t ht => ?_) ?_
  · change w (F t (h.symm 0)) = 0
    rw [hs0, ht.2.1]; exact hw.2.1
  · have h1 : (fun z => w (F t₀ (h.symm z))) = fun z => w (h.symm z) := funext fun z => by rw [hF₀]
    rw [h1]
    exact (hw.analytic_change hh).2.2

/-! ## 4. The coordinates -/

/-- The inverses of a family of homeomorphisms of a compact Hausdorff space are continuous in the parameter and the point together. -/
theorem continuousAt_symm_family {T S : Type*} [TopologicalSpace T] [TopologicalSpace S] [CompactSpace S] [T2Space S] {H : T → S ≃ₜ S} {t : T} (h : ∀ x, ContinuousAt (fun p : T × S => H p.1 p.2) (t, x)) (y : S) :
    ContinuousAt (fun q : T × S => (H q.1).symm q.2) (t, y) := by
  intro U hU
  obtain ⟨U', u1, u2, u3⟩ := _root_.mem_nhds_iff.1 hU
  have h1 : ∀ᶠ q : T × S in 𝓝 (t, y), ∀ z ∈ U'ᶜ, H q.1 z ≠ q.2 := by
    refine u2.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun z hz => ?_
    have h2 : H t z ≠ y := fun e => hz (by rw [← e] at u3; simpa using u3)
    have c1 : ContinuousAt (fun p : (T × S) × S => H p.1.1 p.2) ((t, y), z) := ContinuousAt.comp (g := fun p : T × S => H p.1 p.2) (f := fun p : (T × S) × S => (p.1.1, p.2)) (x := ((t, y), z)) (h z) (by fun_prop)
    have c2 : ContinuousAt (fun p : (T × S) × S => p.1.2) ((t, y), z) := by fun_prop
    exact (c1.prodMk c2).eventually ((isClosed_diagonal (X := S)).isOpen_compl.mem_nhds h2)
  refine mem_map.2 ?_
  filter_upwards [h1] with q hq
  exact u1 (by_contra fun hn => hq _ hn ((H q.1).apply_symm_apply q.2))

/-- **The coordinate of a sphere with two punctures depends smoothly on the complex structure.**  Let `C` be a component which is a sphere, `a ≠ b` in `C`, `j(t)` a smooth family of complex structures with `j(t₀) = j` which is constant near `a` and `b`, and
`φ`, `φ' = 1/φ` coordinates of `(C, j)` with `φ(a) = 0`, `φ'(b) = 0`.  There are coordinates `φ_t`, `φ'_t = 1/φ_t` of `(C, j(t))` with `φ_t(a) = 0`, `φ'_t(b) = 0`, which for given holomorphic coordinates `h` at `a`, `h'` at `b` are `ζ exp V(t, ζ)` and
`ζ exp V'(t, ζ)`; the functions `V`, `V'` are smooth in `(t, ζ)` and holomorphic in `ζ`, also at `ζ = 0`.
The inverses of `φ_t`, `φ'_t` are continuous in `(t, w)`. -/
theorem exists_family_cylCoord_cont {a b : X.S} (hs : SimplyConnectedSpace (connectedComponent a)) (hb : b ∈ connectedComponent a) (hab : a ≠ b) (h0 : j t₀ = X.j) (hJ : ∀ᶠ t in 𝓝 t₀, SmoothJ j t) {N : Set X.S} (ha : N ∈ 𝓝 a) (hb' : N ∈ 𝓝 b)
    (hj : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ N, (j t).J x = X.j.J x) {φ φ' h h' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsCylCoord a b φ φ') (hh : X.IsHolChart h a) (hh' : X.IsHolChart h' b) :
    ∃ (Φ Φ' : T → OpenPartialHomeomorph X.S ℂ) (V V' : T × ℂ → ℂ), (∀ᶠ t in 𝓝 t₀, (X.withJ (j t)).IsCylCoord a b (Φ t) (Φ' t)) ∧ (∀ x, Φ t₀ x = φ x) ∧ (∀ x, Φ' t₀ x = φ' x) ∧ IsHolFam V t₀ ∧ IsHolFam V' t₀ ∧
      (∀ᶠ q : T × ℂ in 𝓝 (t₀, (0 : ℂ)), Φ q.1 (h.symm q.2) = q.2 * Complex.exp (V q)) ∧ (∀ᶠ q : T × ℂ in 𝓝 (t₀, (0 : ℂ)), Φ' q.1 (h'.symm q.2) = q.2 * Complex.exp (V' q)) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ w : ℂ, ContinuousAt (fun q : T × ℂ => (Φ q.1).symm q.2) (t, w) ∧ ContinuousAt (fun q : T × ℂ => (Φ' q.1).symm q.2) (t, w) := by
  classical
  have : Nonempty X.S := ⟨a⟩
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨F, f1, f2⟩ := exists_sphereIsoFam hs hb hab h0 hJ
  have hca : connectedComponent a ∈ 𝓝 a := isOpen_connectedComponent.mem_nhds mem_connectedComponent
  have hcb : connectedComponent a ∈ 𝓝 b := isOpen_connectedComponent.mem_nhds hb
  obtain ⟨V, v1, v2⟩ := exists_sphereGerm f1 (inter_mem ha hca) (f2.mono fun t ht => ⟨fun x hx => (ht.2.1 x hx.2).2, ht.2.2.2.1, ht.2.2.2.2.2⟩) hh hφ.pos (hj.mono fun t ht x hx => ht x hx.1)
  obtain ⟨V', v1', v2'⟩ := exists_sphereGerm f1 (inter_mem hb' hcb) (f2.mono fun t ht => ⟨fun x hx => (ht.2.1 x hx.2).2, ht.2.2.2.2.1, ht.2.2.2.2.2⟩) hh' hφ.neg (hj.mono fun t ht x hx => ht x hx.1)
  let H : T → X.S ≃ₜ X.S := fun t => if ht : Bijective (F t) ∧ Continuous (F t) then Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ht.1) ht.2 else Homeomorph.refl _
  have H1 : ∀ᶠ t in 𝓝 t₀, ∀ x, H t x = F t x := by
    filter_upwards [f2] with t h1 x
    have hc : Continuous (F t) := continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := fun x : X.S => (t, x)) (h1.2.2.2.2.2 x).continuousAt (by fun_prop)
    simp only [H, dif_pos (show Bijective (F t) ∧ Continuous (F t) from ⟨h1.1, hc⟩)]
    rfl
  refine ⟨fun t => (H t).transOpenPartialHomeomorph φ, fun t => (H t).transOpenPartialHomeomorph φ', V, V', ?_, fun x => ?_, fun x => ?_, v1, v1', ?_, ?_, ?_⟩
  · filter_upwards [f2, H1] with t ht hH
    obtain ⟨m1, m2, m3, m4, m5, -⟩ := ht
    have hHF : (H t : X.S → X.S) = F t := funext hH
    -- a coordinate of `(C, j)` composed with `F_t`
    have key : ∀ {ψ : OpenPartialHomeomorph X.S ℂ} {c : X.S}, X.IsHolChart ψ c → ψ.source ⊆ connectedComponent a → F t c = c → (X.withJ (j t)).IsHolChart ((H t).transOpenPartialHomeomorph ψ) c := by
      intro ψ c hψ hsub hc
      refine ⟨by change H t c ∈ ψ.source; rw [hH, hc]; exact hψ.1, by change ψ (H t c) = 0; rw [hH, hc]; exact hψ.2.1, fun y hy => ?_⟩
      have hy : F t y ∈ ψ.source := (congrArg (· ∈ ψ.source) (hH y)).mp hy
      have hyc : y ∈ connectedComponent a := by
        by_contra hn
        exact hn (hsub ((congrArg (· ∈ ψ.source) (m3 y hn)).mp hy))
      obtain ⟨L, b1, b2⟩ := (m2 y hyc).2
      obtain ⟨c1, c2⟩ := hψ.2.2 _ hy
      have b3 := c1.hasMFDerivAt.comp y b1
      have e : ⇑((H t).transOpenPartialHomeomorph ψ) = ⇑ψ ∘ F t := by rw [← hHF]; rfl
      change MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (⇑((H t).transOpenPartialHomeomorph ψ)) y ∧ ∀ v, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (⇑((H t).transOpenPartialHomeomorph ψ)) y ((j t).J y v)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (⇑((H t).transOpenPartialHomeomorph ψ)) y v)
      rw [e]
      refine ⟨b3.mdifferentiableAt, fun v => ?_⟩
      have e2 : ∀ u : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (⇑ψ ∘ F t) y u) = (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (F t y) (L u)) := fun u => congrArg (fun K : E2 →L[ℝ] ℂ => K u) b3.mfderiv
      exact (e2 _).trans (((congrArg (fun u : E2 => (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (F t y) u)) (b2 v)).trans (c2 (L v))).trans (congrArg (Complex.I * ·) (e2 v)).symm)
    have hs' : φ'.source ⊆ connectedComponent a := fun x hx => by
      by_cases h1 : φ' x = 0
      · have h2 : x = b := φ'.injOn hx hφ.neg.1 (h1.trans hφ.neg.2.1.symm)
        rw [h2]; exact hb
      · have h2 : φ.symm (φ' x)⁻¹ ∈ φ.source := φ.map_target (by rw [hφ.target]; trivial)
        rw [← hφ.inv _ h1, φ'.left_inv hx, hφ.source] at h2
        exact h2.1
    refine ⟨key hφ.pos (by rw [hφ.source]; exact sdiff_subset) m4, key hφ.neg hs' m5, hφ.target, hφ.target', ?_, fun w hw => congrArg (H t).symm (hφ.inv w hw)⟩
    change H t ⁻¹' φ.source = connectedComponent a \ {b}
    rw [hφ.source, hHF]
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by_contra fun hn => hn (m3 x hn ▸ h1), fun h3 => h2 ?_⟩
      rw [mem_singleton_iff.1 h3]; exact m5
    · rintro ⟨h1, h2⟩
      exact ⟨(m2 x h1).1, fun h3 => h2 (m1.1 ((mem_singleton_iff.1 h3).trans m5.symm))⟩
  · exact congrArg φ ((H1.self_of_nhds x).trans (f1 x))
  · exact congrArg φ' ((H1.self_of_nhds x).trans (f1 x))
  · filter_upwards [v2, eventually_fst H1] with q h1 h2
    exact (congrArg φ (h2 _)).trans h1
  · filter_upwards [v2', eventually_fst H1] with q h1 h2
    exact (congrArg φ' (h2 _)).trans h1
  · filter_upwards [f2, eventually_eventually_nhds.2 H1] with t ht hH w
    have hc : ∀ x, ContinuousAt (fun p : T × X.S => H p.1 p.2) (t, x) := fun x =>
      (ht.2.2.2.2.2 x).continuousAt.congr_of_eventuallyEq ((continuousAt_fst (p := (t, x))).eventually hH |>.mono fun p hp => hp p.2)
    have key : ∀ {ψ : OpenPartialHomeomorph X.S ℂ}, ψ.target = univ → ContinuousAt (fun q : T × ℂ => ((H q.1).transOpenPartialHomeomorph ψ).symm q.2) (t, w) := fun {ψ} hψ =>
      ContinuousAt.comp (g := fun q : T × X.S => (H q.1).symm q.2) (f := fun q : T × ℂ => (q.1, ψ.symm q.2)) (x := (t, w)) (continuousAt_symm_family hc _)
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := ψ.symm) (f := fun q : T × ℂ => q.2) (x := (t, w)) (ψ.continuousAt_symm (by rw [hψ]; trivial)) continuousAt_snd))
    exact ⟨key hφ.target, key hφ.target'⟩


/-- **The coordinate of a sphere with two punctures depends smoothly on the complex structure.**  Let `C` be a component which is a sphere, `a ≠ b` in `C`, `j(t)` a smooth family of complex structures with `j(t₀) = j` which is constant near `a` and `b`, and
`φ`, `φ' = 1/φ` coordinates of `(C, j)` with `φ(a) = 0`, `φ'(b) = 0`.  There are coordinates `φ_t`, `φ'_t = 1/φ_t` of `(C, j(t))` with `φ_t(a) = 0`, `φ'_t(b) = 0`, which for given holomorphic coordinates `h` at `a`, `h'` at `b` are `ζ exp V(t, ζ)` and
`ζ exp V'(t, ζ)`; the functions `V`, `V'` are smooth in `(t, ζ)` and holomorphic in `ζ`, also at `ζ = 0`. -/
theorem exists_family_cylCoord {a b : X.S} (hs : SimplyConnectedSpace (connectedComponent a)) (hb : b ∈ connectedComponent a) (hab : a ≠ b) (h0 : j t₀ = X.j) (hJ : ∀ᶠ t in 𝓝 t₀, SmoothJ j t) {N : Set X.S} (ha : N ∈ 𝓝 a) (hb' : N ∈ 𝓝 b)
    (hj : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ N, (j t).J x = X.j.J x) {φ φ' h h' : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsCylCoord a b φ φ') (hh : X.IsHolChart h a) (hh' : X.IsHolChart h' b) :
    ∃ (Φ Φ' : T → OpenPartialHomeomorph X.S ℂ) (V V' : T × ℂ → ℂ), (∀ᶠ t in 𝓝 t₀, (X.withJ (j t)).IsCylCoord a b (Φ t) (Φ' t)) ∧ (∀ x, Φ t₀ x = φ x) ∧ (∀ x, Φ' t₀ x = φ' x) ∧ IsHolFam V t₀ ∧ IsHolFam V' t₀ ∧
      (∀ᶠ q : T × ℂ in 𝓝 (t₀, (0 : ℂ)), Φ q.1 (h.symm q.2) = q.2 * Complex.exp (V q)) ∧ ∀ᶠ q : T × ℂ in 𝓝 (t₀, (0 : ℂ)), Φ' q.1 (h'.symm q.2) = q.2 * Complex.exp (V' q) := by
  obtain ⟨Φ, Φ', V, V', k1, k2, k3, k4, k5, k6, k7, -⟩ := exists_family_cylCoord_cont hs hb hab h0 hJ ha hb' hj hφ hh hh'
  exact ⟨Φ, Φ', V, V', k1, k2, k3, k4, k5, k6, k7⟩

end SFT

import SFT.Building.BuildingLimits
import GWMemoir.General.StableCurvesCompact

/-!
# Stable marked points on degenerating surfaces

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179, §2.1 and Appendix 5.2.
F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in Symplectic Field Theory*, Geometry & Topology 7 (2003), 799–888, Section 7.3: the domains are made stable
by additional marked points.

* `exists_aut_of_sphere`: on a component which is a sphere with at most two special points the automorphisms act transitively on the other points.
* **`Degeneration.eventually_stable`**: if noded surfaces `Y_n` with marked points degenerate to a surface without unstable components, then the `Y_n` have no unstable components.
* **`exists_marks`**: a noded surface has marked points outside of given discs such that no component is unstable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Automorphisms of a sphere with two special points -/

/-- A simply connected component is the standard sphere: a parametrization and a holomorphic map which inverts it. -/
theorem exists_spherePar_inv {p : X.S} (h : SimplyConnectedSpace (connectedComponent p)) :
    ∃ (u : X.S → S2) (g : S2 → X.S), P1soHol X u ∧ P1soPar X p g ∧ (∀ q, u (g q) = q) ∧ ∀ y ∈ connectedComponent p, g (u y) = y := by
  obtain ⟨φ, hφ, hp, hp0⟩ := p1so_exists_holChart X p
  obtain ⟨u₁, h₁⟩ := p1ua_main m X p φ hφ hp hp0 1
  obtain ⟨u₂, h₂⟩ := p1ua_main m X p φ hφ hp hp0 Complex.I
  obtain ⟨h, c, G, hc, hh, hG, hhp⟩ := p1ut_mero hφ hp hp0 (p1so_genus_sc _) h₁ h₂
  have hol : P1soHol X (p1utMap X p h) := p1ut_map_hol hφ hp hp0 hc hh hG hhp
  have hinj : InjOn (p1utMap X p h) (connectedComponent p) := p1ut_map_inj hφ hp hp0 hc hh hG hhp
  obtain ⟨g, hg, hug⟩ := p1so_par_of_injOn hol p (p1ut_map_NC hφ hp hp0 hc hh hG hhp) hinj
  exact ⟨_, g, hol, hg, hug, fun y hy => hinj (hg.mem _) hy (hug _)⟩

section Aut

variable {p : X.S} {u : X.S → S2} {g : S2 → X.S}

open Classical in
/-- An automorphism of the sphere as a map of the surface, the identity on the other components. -/
def sphereMap (p : X.S) (u : X.S → S2) (g : S2 → X.S) (φ : S2 → S2) (x : X.S) : X.S := if x ∈ connectedComponent p then g (φ (u x)) else x

lemma sphereMap_on {φ : S2 → S2} {x : X.S} (hx : x ∈ connectedComponent p) : sphereMap p u g φ x = g (φ (u x)) := if_pos hx

lemma sphereMap_off {φ : S2 → S2} {x : X.S} (hx : x ∉ connectedComponent p) : sphereMap p u g φ x = x := if_neg hx

lemma sphereMap_mem (hg : P1soPar X p g) {φ : S2 → S2} {x : X.S} (hx : x ∈ connectedComponent p) : sphereMap p u g φ x ∈ connectedComponent p := by
  rw [sphereMap_on hx]; exact hg.mem _

lemma sphereMap_comp (hg : P1soPar X p g) (hug : ∀ q, u (g q) = q) (hgu : ∀ y ∈ connectedComponent p, g (u y) = y) {φ ψ : S2 → S2} (h : ∀ q, ψ (φ q) = q) (x : X.S) :
    sphereMap p u g ψ (sphereMap p u g φ x) = x := by
  by_cases hx : x ∈ connectedComponent p
  · rw [sphereMap_on (sphereMap_mem hg hx), sphereMap_on hx, hug, h, hgu x hx]
  · rw [sphereMap_off (x := sphereMap p u g φ x) (by rwa [sphereMap_off hx]), sphereMap_off hx]

lemma isOpen_comp (p : X.S) : IsOpen (connectedComponent p) := p1ut_isOpen_comp X p

lemma sphereMap_smooth (hu : P1soHol X u) (hg : P1soPar X p g) {φ : S2 → S2} (hφ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (sphereMap p u g φ) := by
  intro x
  by_cases hx : x ∈ connectedComponent p
  · refine ((hg.smooth.comp (hφ.comp hu.smooth)) x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_comp p).mem_nhds hx] with y hy using sphereMap_on hy
  · refine (contMDiff_id x).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hx] with y hy using sphereMap_off hy

lemma sphereMap_holo (hu : P1soHol X u) (hg : P1soPar X p g) (Φ : HolAutS2) (x : X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sphereMap p u g Φ.φ) x).comp (X.j.J x) =
      (X.j.J (sphereMap p u g Φ.φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sphereMap p u g Φ.φ) x) := by
  by_cases hx : x ∈ connectedComponent p
  · have e : sphereMap p u g Φ.φ =ᶠ[𝓝 x] fun y => g (Φ.φ (u y)) := by
      filter_upwards [(isOpen_comp p).mem_nhds hx] with y hy using sphereMap_on hy
    have hd : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => g (Φ.φ (u y))) x : E2 →L[ℝ] E2) w =
        p1soDg X g (Φ.φ (u x)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ (u x) : E2 →L[ℝ] E2) (p1soDu X u x w)) := fun w => by
      have e1 := (hu.smooth x).mdifferentiableAt (by simp)
      have e2 := Φ.smooth_φ.mdifferentiable (by simp) (u x)
      have e3 := hg.smooth.mdifferentiable (by simp) (Φ.φ (u x))
      exact congrArg (fun T : E2 →L[ℝ] E2 => T w) (e3.hasMFDerivAt.comp x (e2.hasMFDerivAt.comp x e1.hasMFDerivAt)).mfderiv
    rw [e.mfderiv_eq, e.self_of_nhds]
    refine ContinuousLinearMap.ext fun v => ?_
    refine (hd (X.j.J x v)).trans ?_
    rw [hu.holo]
    refine (congrArg (p1soDg X g (Φ.φ (u x))) (Φ.holo _ _).symm).trans ((hg.holo _ _).trans ?_)
    exact congrArg (X.j.J (g (Φ.φ (u x)))) (hd v).symm
  · have e : sphereMap p u g Φ.φ =ᶠ[𝓝 x] id := by
      filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hx] with y hy using sphereMap_off hy
    rw [e.mfderiv_eq, e.self_of_nhds, mfderiv_id]
    rfl

end Aut

/-- **A sphere with at most two special points**: the automorphisms of the surface act transitively on the other points of the component. -/
theorem exists_aut_of_sphere {p a b y y' : X.S} (h : SimplyConnectedSpace (connectedComponent p)) (hab : a ≠ b) (ha : a ∈ connectedComponent p) (hb : b ∈ connectedComponent p)
    (hs : X.special ∩ connectedComponent p ⊆ {a, b}) (hy : y ∈ connectedComponent p) (hy' : y' ∈ connectedComponent p) (h1 : y ∉ ({a, b} : Set X.S)) (h2 : y' ∉ ({a, b} : Set X.S)) :
    ∃ f : X.Iso X, f.φ y = y' := by
  obtain ⟨u, g, hu, hg, hug, hgu⟩ := exists_spherePar_inv h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h1 h2
  have hui : ∀ {x x'}, x ∈ connectedComponent p → x' ∈ connectedComponent p → x ≠ x' → u x ≠ u x' := fun hx hx' hne he =>
    hne (by rw [← hgu _ hx, ← hgu _ hx', he])
  have key : ∀ {z}, z ∈ connectedComponent p → z ≠ a → z ≠ b → Injective ![u a, u b, u z] := fun hz h1 h2 => by
    have e1 := hui ha hb hab
    have e2 := hui hz ha h1
    have e3 := hui hz hb h2
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij e1 | exact absurd hij.symm e1 | exact absurd hij e2 | exact absurd hij.symm e2 | exact absurd hij e3 | exact absurd hij.symm e3
  obtain ⟨Φ, hΦ⟩ := exists_holAut_three (key hy h1.1 h1.2) (key hy' h2.1 h2.2)
  have k0 : Φ.φ (u a) = u a := hΦ 0
  have k1 : Φ.φ (u b) = u b := hΦ 1
  have k2 : Φ.φ (u y) = u y' := hΦ 2
  have hfix : ∀ x ∈ X.special, sphereMap p u g Φ.φ x = x := fun x hx => by
    by_cases hxC : x ∈ connectedComponent p
    · rw [sphereMap_on hxC]
      rcases hs ⟨hx, hxC⟩ with rfl | hx
      · rw [k0, hgu _ hxC]
      · obtain rfl : x = b := hx
        rw [k1, hgu _ hxC]
    · exact sphereMap_off hxC
  refine ⟨{ φ := { toFun := sphereMap p u g Φ.φ
                   invFun := sphereMap p u g Φ.ψ
                   left_inv := sphereMap_comp hg hug hgu Φ.left
                   right_inv := sphereMap_comp hg hug hgu Φ.right
                   contMDiff_toFun := sphereMap_smooth hu hg Φ.smooth_φ
                   contMDiff_invFun := sphereMap_smooth hu hg Φ.smooth_ψ }
            holo := sphereMap_holo hu hg Φ
            marked := fun i => hfix _ (Or.inl ⟨i, rfl⟩)
            nodes := ?_ }, ?_⟩
  · have h1 : ∀ q ∈ X.nodes, Sym2.map (sphereMap p u g Φ.φ) q = q := fun q hq =>
      (Sym2.map_congr fun x hx => hfix x (Or.inr ⟨q, hq, hx⟩)).trans (congrFun Sym2.map_id q)
    change Sym2.map (sphereMap p u g Φ.φ) '' X.nodes = X.nodes
    rw [image_congr h1, image_id']
  · change sphereMap p u g Φ.φ y = y'
    rw [sphereMap_on hy, k2, hgu _ hy']

/-! ## 2. Stability of the surfaces of a degenerating family -/

section Family

variable {ι : Type} {𝒰 : Ultrafilter ι} {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface m}

/-- A surface without unstable components has finitely many automorphisms. -/
theorem finite_iso_of_stable (h : ∀ x, ¬ X.IsUnstableComponent x) : Finite (X.Iso X) := by
  have h1 : (MarkedSurface.ofOrdered X).IsStable := MarkedSurface.isStable_of_components (MarkedSurface.admissible_ofOrdered X) fun x hx => h x (by
    have e : (MarkedSurface.ofOrdered X).marks = range X.marked := by
      ext y
      constructor
      · intro hy; obtain ⟨i, hi⟩ := mem_iUnion.1 hy; exact ⟨i, (mem_singleton_iff.1 hi).symm⟩
      · rintro ⟨i, rfl⟩; exact mem_iUnion.2 ⟨i, rfl⟩
    rw [e] at hx; exact hx)
  have : Finite (MarkedSurface.ofOrdered X).Aut := h1
  refine Finite.of_injective (β := (MarkedSurface.ofOrdered X).Aut) (fun f => ⟨⟨f.φ, f.holo, fun i => i.elim0, f.nodes⟩, fun l => by
    change f.φ '' {X.marked l} = {X.marked l}
    rw [image_singleton, f.marked]⟩) fun f f' hf => NodalSurface.Iso.ext fun x => ?_
  exact congrArg (fun g : (MarkedSurface.ofOrdered X).Aut => (MarkedSurface.autIso g).φ x) hf

/-- **Points of a component of `Y_n` which converge.** Let `t_n ∈ Y_n`. Then there are an injective map `h` of the punctured unit disc into `X` and points `S_n(z)` in the component of `t_n` with
`S_n(z) → h(z)`. -/
theorem exists_points_in_component (Φ : Degeneration 𝒰 𝒟 Y) (t : ∀ n, (Y n).S) :
    ∃ (h : ℂ → X.S) (S : ℂ → ∀ n, (Y n).S), InjOn h (ball 0 1 \ {0}) ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, Φ.Lim (S z) (h z) ∧ ∀ᶠ n in 𝒰, S z n ∈ connectedComponent (t n) := by
  rcases Φ.lim_or_esc' t with ⟨q, hq⟩ | ⟨x, hx⟩
  · have hqn := Φ.lim_notMem hq
    obtain ⟨-, h1, h2, h3⟩ := Φ.coord_hol q hqn
    refine ⟨fun z => (Φ.coord q).symm z, fun z n => (Φ.coords q n).symm z, fun z hz w hw e => (Φ.coord q).symm.injOn (h3 hz.1) (h3 hw.1) e, fun z hz =>
      ⟨Φ.lim_coords q hqn z hz.1 _ tendsto_const_nhds, ?_⟩⟩
    have h4 := Φ.coords_lim q hqn 0 (mem_ball_self one_pos) t (by rwa [← h2, (Φ.coord q).left_inv h1])
    filter_upwards [h4.1, h4.2.eventually (ball_mem_nhds _ one_pos), Φ.coords_hol q hqn] with n k1 k2 k3
    have k4 : IsPreconnected ((Φ.coords q n).symm '' ball 0 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image _ ((Φ.coords q n).continuousOn_symm.mono k3.2)
    exact k4.subset_connectedComponent ⟨_, k2, (Φ.coords q n).left_inv k1⟩ ⟨z, hz.1, rfl⟩
  · refine ⟨fun z => 𝒟.pt x z, fun z n => (Φ.W x n).symm z, fun z hz w hw e => ?_, fun z hz => ⟨Φ.lim_W x z hz.2 (mem_ball_zero_iff.1 hz.1).le _ tendsto_const_nhds, ?_⟩⟩
    · exact (𝒟.chart x).symm.injOn (𝒟.mem_target (mem_ball_zero_iff.1 hz.1).le) (𝒟.mem_target (mem_ball_zero_iff.1 hw.1).le) e
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have h5 := (Φ.c_lim x).norm
    rw [norm_zero] at h5
    filter_upwards [hx.1, Φ.W_target x, h5.eventually (gt_mem_nhds hz0)] with n k1 k2 k3
    have k4 : IsPreconnected (Φ.W x n).target := by
      by_cases h0 : Φ.c x n = 0
      · have : (Φ.W x n).target = ball 0 1 := by ext w; rw [k2, mem_ball_zero_iff]; simp [h0]
        rw [this]; exact (convex_ball (0 : ℂ) 1).isPreconnected
      · have : (Φ.W x n).target = {w : ℂ | ‖Φ.c x n‖ < ‖w‖ ∧ ‖w‖ < 1} := by ext w; rw [k2]; simp [h0, and_comm]
        rw [this]; exact SmallDiskStructure.isPreconnected_annulus (norm_pos_iff.2 h0)
    have k5 : z ∈ (Φ.W x n).target := (k2 z).2 ⟨mem_ball_zero_iff.1 hz.1, Or.inr k3⟩
    have k6 := (k4.image _ (Φ.W x n).continuousOn_symm).subset_connectedComponent (x := t n) ⟨_, (Φ.W x n).map_source k1, (Φ.W x n).left_inv k1⟩
    exact k6 ⟨z, k5, rfl⟩

lemma finite_special (Z : NodalSurface m) : Z.special.Finite := (finite_range _).union (finite_nodalPts Z)

/-- A set of at most two points of a component lies in a set of two points which avoids given other points. -/
lemma exists_pair_avoiding {p : X.S} {A F : Set X.S} (hA : A.Finite) (h2 : A.ncard ≤ 2) (hs : A ⊆ connectedComponent p) (hF : F.Finite) (hd : Disjoint A F) :
    ∃ a b, a ≠ b ∧ a ∈ connectedComponent p \ F ∧ b ∈ connectedComponent p \ F ∧ A ⊆ {a, b} := by
  have hinf : (connectedComponent p \ F).Infinite := (infinite_of_mem_nhds p ((isOpen_comp p).mem_nhds mem_connectedComponent)).sdiff hF
  obtain ⟨t, h1, h3, h4⟩ := hinf.exists_superset_ncard_eq (show A ⊆ connectedComponent p \ F from fun x hx => ⟨hs hx, Set.disjoint_left.1 hd hx⟩) hA h2
  obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 h4
  exact ⟨a, b, hab, h3 (by simp), h3 (by simp), h1⟩

/-- **Stability is open under degeneration.** If the surfaces `Y_n`, with at least one marked point, degenerate to a surface without unstable components, then `Y_n` has no unstable component for
large `n`: otherwise the automorphisms of the unstable components would have infinitely many limits. -/
theorem _root_.GWMemoir.General.Degeneration.eventually_stable (Φ : Degeneration 𝒰 𝒟 Y) (hm : 0 < m) (hst : ∀ x, ¬ X.IsUnstableComponent x) :
    ∀ᶠ n in 𝒰, ∀ x, ¬ (Y n).IsUnstableComponent x := by
  classical
  by_contra hcon
  have h1 : ∀ᶠ n in 𝒰, ∃ x, (Y n).IsUnstableComponent x := (Ultrafilter.eventually_not.2 hcon).mono fun n hn => by push Not at hn; exact hn
  let t : ∀ n, (Y n).S := fun n => if h : ∃ x, (Y n).IsUnstableComponent x then h.choose else Classical.arbitrary _
  have ht : ∀ᶠ n in 𝒰, (Y n).IsUnstableComponent (t n) := h1.mono fun n h => by
    have : t n = h.choose := dif_pos h
    rw [this]; exact h.choose_spec
  -- the component is a sphere with at most two special points
  have hs : ∀ᶠ n in 𝒰, SimplyConnectedSpace (connectedComponent (t n)) ∧ ((Y n).special ∩ connectedComponent (t n)).ncard ≤ 2 := ht.mono fun n hn => by
    rcases hn with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso
      have h3 : connectedComponent (t n) = univ := eq_univ_of_isClopen_saturated (X := Y n) ⟨isClosed_connectedComponent, p1ut_isOpen_comp _ _⟩ ⟨_, mem_connectedComponent⟩
        fun a b hab ha => absurd (show a ∈ (Y n).special ∩ connectedComponent (t n) from ⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩) (by rw [h2]; exact notMem_empty a)
      have h4 : (Y n).marked ⟨0, hm⟩ ∈ (Y n).special ∩ connectedComponent (t n) := ⟨Or.inl ⟨_, rfl⟩, by rw [h3]; trivial⟩
      rw [h2] at h4; exact h4
  obtain ⟨h, S, hinj, hS⟩ := exists_points_in_component Φ t
  -- points with a limit which is not special are not special
  set Ω : Set ℂ := (ball 0 1 \ {0}) \ h ⁻¹' range X.marked with hΩ
  have hns : ∀ z ∈ Ω, ∀ᶠ n in 𝒰, S z n ∉ (Y n).special := fun z hz => by
    refine Ultrafilter.eventually_not.2 fun hc => ?_
    rcases Ultrafilter.eventually_or.1 (hc.mono fun n hn => hn) with h2 | h2
    · obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h2
      exact hz.2 ⟨i, Φ.lim_unique (Φ.lim_congr (Φ.lim_marked i) hi) (hS z hz.1).1⟩
    · exact Φ.not_lim_of_nodal h2 _ (hS z hz.1).1
  have hΩi : Ω.Infinite := by
    have h1 : (ball (0 : ℂ) 1 \ {0}).Infinite := (infinite_of_mem_nhds 0 (ball_mem_nhds _ one_pos)).sdiff (finite_singleton _)
    have h2 : ((ball (0 : ℂ) 1 \ {0}) ∩ h ⁻¹' range X.marked).Finite :=
      Finite.of_finite_image ((finite_range X.marked).subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)) (hinj.mono inter_subset_left)
    exact (h1.sdiff h2).mono fun z hz => ⟨hz.1, fun hz' => hz.2 ⟨hz.1, hz'⟩⟩
  obtain ⟨z₀, hz₀⟩ := hΩi.nonempty
  have key : ∀ z ∈ Ω, ∃ φ₀ : X.Iso X, φ₀.φ (h z₀) = h z := fun z hz => by
    have h2 : ∀ᶠ n in 𝒰, ∃ f : (Y n).Iso (Y n), f.φ (S z₀ n) = S z n := by
      filter_upwards [hs, (hS z₀ hz₀.1).2, (hS z hz.1).2, hns z₀ hz₀, hns z hz] with n ⟨k1, k2⟩ k3 k4 k5 k6
      obtain ⟨a, b, hab, ha, hb, k7⟩ := exists_pair_avoiding ((finite_special (Y n)).inter_of_left _) k2 inter_subset_right (F := {S z₀ n, S z n}) (toFinite _) (by
        rw [Set.disjoint_left]
        rintro y ⟨hy, -⟩ (rfl | hy')
        · exact k5 hy
        · exact k6 (mem_singleton_iff.1 hy' ▸ hy))
      simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at ha hb
      exact exists_aut_of_sphere k1 hab ha.1 hb.1 k7 k3 k4 (by simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨fun h => ha.2.1 h.symm, fun h => hb.2.1 h.symm⟩)
        (by simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨fun h => ha.2.2 h.symm, fun h => hb.2.2 h.symm⟩)
    let f : ∀ n, (Y n).Iso (Y n) := fun n => if h' : ∃ f : (Y n).Iso (Y n), f.φ (S z₀ n) = S z n then h'.choose else NodalSurface.Iso.refl _
    have hf : ∀ᶠ n in 𝒰, (f n).φ (S z₀ n) = S z n := h2.mono fun n h' => by
      have : f n = h'.choose := dif_pos h'
      rw [this]; exact h'.choose_spec
    let I : IsoData Φ Φ (fun _ _ => ()) (fun _ => ()) (fun _ _ => ()) fun _ => () :=
      { φ := f
        comm := Eventually.of_forall fun _ _ => rfl
        maps := ⟨continuous_const, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
        maps' := ⟨continuous_const, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
        stable := fun p hp => absurd hp (hst p)
        stable' := fun p hp => absurd hp (hst p) }
    obtain ⟨φ₀, -, h3, -⟩ := I.exists_limit_iso
    exact ⟨φ₀, Φ.lim_unique (Φ.lim_congr (h3 _ _ (hS z₀ hz₀.1).1) hf) (hS z hz.1).1⟩
  have hf := finite_iso_of_stable hst
  choose! F hF using key
  exact hΩi (Finite.of_injOn (f := F) (t := univ) (fun _ _ => mem_univ _) (fun z hz w hw e => hinj hz.1 hw.1 (by rw [← hF z hz, ← hF w hw, e])) (toFinite _))

end Family

/-! ## 3. The existence of marked points -/

section Marks

variable {𝒟 : SmallDiskStructure X}

/-- Every component has infinitely many points outside of the closed discs. -/
theorem infinite_off_discs (𝒟 : SmallDiskStructure X) (p : X.S) : (connectedComponent p \ ⋃ x, 𝒟.cdisk x 1).Infinite := by
  have hfin := (finite_nodalPts X).to_subtype
  by_cases h : ∃ x, (connectedComponent p ∩ 𝒟.cdisk x 1).Nonempty
  swap
  · have e : connectedComponent p \ ⋃ x, 𝒟.cdisk x 1 = connectedComponent p := by
      refine sdiff_eq_left.2 (Set.disjoint_left.2 fun y hy hy' => ?_)
      obtain ⟨x, hx⟩ := mem_iUnion.1 hy'
      exact h ⟨x, y, hy, hx⟩
    rw [e]; exact infinite_of_mem_nhds p ((isOpen_comp p).mem_nhds mem_connectedComponent)
  obtain ⟨x, y, hy, hyx⟩ := h
  have h1 : IsPreconnected (𝒟.cdisk x 1) := by
    rw [SmallDiskStructure.cdisk_eq_image le_rfl]
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (SmallDiskStructure.continuousOn_pt x)
  have hq : 𝒟.pt x 1 ∈ connectedComponent p := by
    rw [connectedComponent_eq hy]
    exact h1.subset_connectedComponent hyx (SmallDiskStructure.pt_mem_cdisk (by simp) (by simp))
  have h2 : IsClosed (⋃ y : {y // y ≠ x}, 𝒟.cdisk y.1 1) := isClosed_iUnion_of_finite fun y => SmallDiskStructure.isClosed_cdisk y.1 le_rfl
  have h3 : 𝒟.pt x 1 ∉ ⋃ y : {y // y ≠ x}, 𝒟.cdisk y.1 1 := fun h => by
    obtain ⟨y, hy⟩ := mem_iUnion.1 h
    exact y.2 (SmallDiskStructure.eq_of_mem hy (SmallDiskStructure.pt_mem_cdisk (by simp) (by simp)))
  have h1t : (1 : ℂ) ∈ (𝒟.chart x).target := SmallDiskStructure.mem_target (by simp)
  have hc : ContinuousAt (fun s : ℝ => (1 + s : ℂ)) 0 := by fun_prop
  have e0 : (1 + ((0 : ℝ) : ℂ)) = 1 := by simp
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, (1 + s : ℂ) ∈ (𝒟.chart x).target := hc.eventually_mem (by rw [e0]; exact (𝒟.chart x).open_target.mem_nhds h1t)
  have hc' : ContinuousAt (fun s : ℝ => 𝒟.pt x (1 + s : ℂ)) 0 := by
    have := (𝒟.chart x).continuousAt_symm h1t
    exact ContinuousAt.comp (g := (𝒟.chart x).symm) (f := fun s : ℝ => (1 + s : ℂ)) (by rw [e0]; exact this) hc
  have h5 : ∀ᶠ s : ℝ in 𝓝 0, 𝒟.pt x (1 + s : ℂ) ∈ connectedComponent p \ ⋃ y : {y // y ≠ x}, 𝒟.cdisk y.1 1 :=
    hc'.eventually_mem (by rw [e0]; exact ((isOpen_comp p).sdiff h2).mem_nhds ⟨hq, h3⟩)
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 (h4.and h5)
  have h7 : ∀ s ∈ Ioo (0 : ℝ) ε, (1 + s : ℂ) ∈ (𝒟.chart x).target ∧ 𝒟.pt x (1 + s : ℂ) ∈ connectedComponent p \ ⋃ y : {y // y ≠ x}, 𝒟.cdisk y.1 1 :=
    fun s hs => h6 (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
  refine infinite_of_injOn_mapsTo (f := fun s : ℝ => 𝒟.pt x (1 + s : ℂ)) (s := Ioo 0 ε) (fun s hs s' hs' h => ?_) (fun s hs => ⟨(h7 s hs).2.1, fun h => ?_⟩) (Ioo_infinite hε)
  · have := (𝒟.chart x).symm.injOn (h7 s hs).1 (h7 s' hs').1 h
    exact Complex.ofReal_injective (add_left_cancel this)
  · obtain ⟨y, hy⟩ := mem_iUnion.1 h
    by_cases hyx : y = x
    · subst hyx
      have h8 := hy.2
      have h9 : 𝒟.chart y (𝒟.pt y (1 + s : ℂ)) = 1 + s := (𝒟.chart y).right_inv (h7 s hs).1
      rw [h9, show (1 + s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])] at h8
      linarith [hs.1]
    · exact (h7 s hs).2.2 (mem_iUnion.2 ⟨⟨y, hyx⟩, hy⟩)

/-- **Marked points which make a surface stable.** For a noded surface `X`, a small disk structure and a finite set `G` outside of the closed discs there are finitely many marked points, outside of
the closed discs and among them those of `G`, such that no component is unstable. -/
theorem exists_marks {X : NodalSurface 0} (𝒟 : SmallDiskStructure X) {G : Set X.S} (hG : G.Finite) (hG' : ∀ x, Disjoint G (𝒟.cdisk x 1)) :
    ∃ (m : ℕ) (_ : 0 < m) (μ : Fin m ↪ X.S) (h : ∀ i, μ i ∉ General.nodalPts X), (∀ x i, μ i ∉ 𝒟.cdisk x 1) ∧ G ⊆ range μ ∧ ∀ x, ¬ (withMarks X μ h).IsUnstableComponent x := by
  choose T hT1 hT2 using fun p : X.S => (infinite_off_discs 𝒟 p).exists_subset_ncard_eq 3
  have hTf : ∀ p, (T p).Finite := fun p => finite_of_ncard_pos (by rw [(hT2 p).2]; norm_num)
  have hfc : Finite (ConnectedComponents X.S) := inferInstance
  set P : Set X.S := G ∪ ⋃ c : ConnectedComponents X.S, T (Quot.out c) with hP
  have hPf : P.Finite := hG.union (finite_iUnion fun c => hTf _)
  have hPd : ∀ y ∈ P, ∀ x, y ∉ 𝒟.cdisk x 1 := by
    rintro y (hy | hy) x hx
    · exact Set.disjoint_left.1 (hG' x) hy hx
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hy
      exact (hT1 _ hc).2 (mem_iUnion.2 ⟨x, hx⟩)
  have := hPf.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  set μ : Fin m ↪ X.S := e.symm.toEmbedding.trans (Function.Embedding.subtype _) with hμ
  have hr : range μ = P := by
    change range (Subtype.val ∘ e.symm) = P
    rw [range_comp, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  have h' : ∀ x i, μ i ∉ 𝒟.cdisk x 1 := fun x i => hPd _ (hr ▸ mem_range_self i) x
  have h : ∀ i, μ i ∉ General.nodalPts X := fun i hi => h' ⟨_, hi⟩ i (SmallDiskStructure.self_mem_cdisk ⟨_, hi⟩ zero_le_one)
  have h3 : ∀ x : X.S, ∃ T' ⊆ range μ, T' ⊆ connectedComponent x ∧ T'.ncard = 3 := fun x => by
    have e1 : connectedComponent (Quot.out (ConnectedComponents.mk x)) = connectedComponent x := ConnectedComponents.coe_eq_coe.1 (Quot.out_eq _)
    refine ⟨T (Quot.out (ConnectedComponents.mk x)), ?_, fun y hy => e1 ▸ (hT1 _ hy).1, (hT2 _).2⟩
    rw [hr]; exact subset_union_of_subset_right (subset_iUnion (fun c : ConnectedComponents X.S => T (Quot.out c)) _) _
  have x₀ : X.S := Classical.arbitrary _
  obtain ⟨T₀, k1, -, k3⟩ := h3 x₀
  obtain ⟨y₀, hy₀⟩ := nonempty_of_ncard_ne_zero (by rw [k3]; norm_num : T₀.ncard ≠ 0)
  obtain ⟨i₀, -⟩ := k1 hy₀
  refine ⟨m, i₀.pos, μ, h, h', by rw [hr]; exact subset_union_left, fun x hx => ?_⟩
  obtain ⟨T', j1, j2, j3⟩ := h3 x
  have j4 : T' ⊆ (withMarks X μ h).special ∩ connectedComponent x := fun y hy => ⟨Or.inl (j1 hy), j2 hy⟩
  rcases hx with ⟨-, h2⟩ | ⟨-, h2⟩
  · have := ncard_le_ncard j4 ((finite_special (withMarks X μ h)).inter_of_left _)
    omega
  · have : T' ⊆ ∅ := h2 ▸ j4
    rw [subset_empty_iff.1 this, ncard_empty] at j3; omega

end Marks

end SFT

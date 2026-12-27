import SFT.Building.DegenerationParams

/-!
# Degenerating surfaces as glued surfaces with given discs and given complex structures

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179, Theorems 2.13 and 2.19 and §2.2.
F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in Symplectic Field Theory*, Geometry & Topology 7 (2003), 799–888, Sections 4.5 and 7.3.

In `SFT.Building.DegenerationParams` degenerating surfaces are the members of a uniformizing family of the limit with ordered marked points. For the charts of the space of buildings the discs and the family
of complex structures belong to the building. This file changes them.

* **`exists_glued_params`**: let `Y_n`, with marked points, degenerate to `X`, a surface without unstable components. Let `𝒟₁` be any small disk structure and `J(v)` a smooth family of complex structures
  with `J(0) = j` which is constant on the discs of `𝒟₁` and which represents the deformations of `X`. Then for large `n` the surfaces `Y_n` are the glued surfaces `(S_{c_n}, J(v_n))` with `c_n → 0`,
  `v_n → 0`, with the same marked points, and the convergence of points in the degenerating family is the convergence in `X`.
* `exists_marks_tendsto_of`: marked points of `Y_n` which converge to given ones, with given values at some of them.
* **`exists_glued_params_of_marks`**: the result for surfaces without marked points, with given convergent points `t_n(z)`, `z ∈ G`: the isomorphisms map `[z]` to `t_n(z)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ}

/-! ## 1. The comparison with glued surfaces -/

section Compare

variable {X : NodalSurface m} {𝒟 𝒟₁ : SmallDiskStructure X} {Y : ι → NodalSurface m}

/-- **The comparison.** Let `Y_n` degenerate to `X`, which has no unstable components, and let `Y_n` be isomorphic to glued surfaces of `X` with parameters which converge to `(0, j)`. Then the two
notions of convergence of points are the same up to an automorphism of `X`. -/
theorem exists_iso_glued (hst : ∀ x, ¬ X.IsUnstableComponent x) (Φ : Degeneration 𝒰 𝒟 Y) {c : ι → PlumbingPar X} (hc : Tendsto c 𝒰 (𝓝 0)) {k : ι → AlmostComplexStructure E2 X.S}
    (hk : Tendsto k 𝒰 (𝓝 X.j)) (ha : ∀ n, 𝒟₁.AgreesOn (k n)) (e : ∀ n, (𝒟₁.glueC (c n) (k n) (ha n)).Iso (Y n)) :
    ∃ g : X.Iso X, (∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 (g.φ q)) ∧ ∀ᶠ n in 𝒰, t n = (e n).φ (𝒟₁.proj (c n) (p n))) ∧
      ∀ (p : ι → X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 (g.φ q)) → Φ.Lim (fun n => (e n).φ (𝒟₁.proj (c n) (p n))) q := by
  obtain ⟨Φ', hL, -, -⟩ := exists_gluedDegeneration (𝒰 := 𝒰) (X := X) (𝒟 := 𝒟₁) (c := (0 : PlumbingPar X)) (cc := c) (k := X.j) (kk := k)
    SmallDiskStructure.agreesOn_j ha hc (chartsConverge_of_tendsto hk)
  let e₀ : X.Iso (𝒟₁.glueC (0 : PlumbingPar X) X.j SmallDiskStructure.agreesOn_j) := SmallDiskStructure.glueZeroIso (X := X) (𝒟 := 𝒟₁) (k := X.j) SmallDiskStructure.agreesOn_j
  let I : IsoData Φ Φ' (fun _ _ => ()) (fun _ => ()) (fun _ _ => ()) fun _ => () :=
    { φ := fun n => (e n).symm
      comm := Eventually.of_forall fun _ _ => rfl
      maps := ⟨continuous_const, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
      maps' := ⟨continuous_const, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
      stable := fun p hp => absurd hp (hst p)
      stable' := StableWith.of_iso e₀ (u := fun _ => ()) (fun p hp => absurd hp (hst p)) fun _ => rfl }
  obtain ⟨φ₀, -, h3, -⟩ := I.exists_limit_iso
  let g : X.Iso X := φ₀.trans e₀.symm
  have hg : ∀ q, 𝒟₁.proj (0 : PlumbingPar X) (g.φ q) = φ₀.φ q := fun q => e₀.φ.apply_symm_apply _
  refine ⟨g, fun t q ht => ?_, fun p q hq hp => ?_⟩
  · have h4 := (hL _ _).1 (h3 t q ht)
    rw [← hg q] at h4
    obtain ⟨p, hp, h5⟩ := GluedLim.exists_lift hc (fun x hx => absurd rfl hx) h4
    exact ⟨p, hp, h5.mono fun n hn => ((e n).φ.apply_symm_apply (t n)).symm.trans (congrArg (e n).φ hn)⟩
  · have hgq : g.φ q ∉ nodalPts X := fun h => hq ((mem_nodalPts_iso g).1 h)
    have h4 : Φ'.Lim (fun n => 𝒟₁.proj (c n) (p n)) (φ₀.φ q) :=
      (hL _ _).2 ⟨g.φ q, fun x hx => absurd rfl hx, hgq, hg q, p, hp, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨φ₁, -, h5, -⟩ := I.symm.exists_limit_iso
    have h6 : Φ.Lim (fun n => (e n).φ (𝒟₁.proj (c n) (p n))) (φ₁.φ (φ₀.φ q)) := h5 _ _ h4
    have h7 := h3 _ _ h6
    have h8 : φ₀.φ (φ₁.φ (φ₀.φ q)) = φ₀.φ q := Φ'.lim_unique (Φ'.lim_congr h7 (Eventually.of_forall fun n => (e n).φ.symm_apply_apply _)) h4
    rw [φ₀.φ.injective h8] at h6
    exact h6

/-- Two sequences which converge to points which are not nodal, and which agree in the glued surfaces for large `n`, have the same limit. -/
theorem lim_unique_glued {c : ι → PlumbingPar X} (hc : Tendsto c 𝒰 (𝓝 0)) {p p' : ι → X.S} {q q' : X.S} (hq : q ∉ nodalPts X) (hq' : q' ∉ nodalPts X) (hp : Tendsto p 𝒰 (𝓝 q))
    (hp' : Tendsto p' 𝒰 (𝓝 q')) (h : ∀ᶠ n in 𝒰, 𝒟₁.proj (c n) (p n) = 𝒟₁.proj (c n) (p' n)) : q = q' := by
  obtain ⟨Φ', hL, -, -⟩ := exists_gluedDegeneration (𝒰 := 𝒰) (X := X) (𝒟 := 𝒟₁) (c := (0 : PlumbingPar X)) (cc := c) (k := X.j) (kk := fun _ => X.j)
    SmallDiskStructure.agreesOn_j (fun _ => SmallDiskStructure.agreesOn_j) hc (chartsConverge_of_tendsto tendsto_const_nhds)
  let e₀ : X.Iso (𝒟₁.glueC (0 : PlumbingPar X) X.j SmallDiskStructure.agreesOn_j) := SmallDiskStructure.glueZeroIso (X := X) (𝒟 := 𝒟₁) (k := X.j) SmallDiskStructure.agreesOn_j
  have key : ∀ (r : ι → X.S) (s : X.S), s ∉ nodalPts X → Tendsto r 𝒰 (𝓝 s) → Φ'.Lim (fun n => 𝒟₁.proj (c n) (r n)) (𝒟₁.proj 0 s) := fun r s hs hr =>
    (hL _ _).2 ⟨s, fun x hx => absurd rfl hx, hs, rfl, r, hr, Eventually.of_forall fun _ => rfl⟩
  have h1 := Φ'.lim_unique (Φ'.lim_congr (key p q hq hp) h) (key p' q' hq' hp')
  exact e₀.φ.injective h1

end Compare

/-! ## 2. The change of the discs and of the structures -/

section Change

variable {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface m}

/-- **Degenerating surfaces are glued surfaces with given discs and given structures.** -/
theorem exists_glued_params (hm : 0 < m) (hst : ∀ x, ¬ X.IsUnstableComponent x) (Φ : Degeneration 𝒰 𝒟 Y) {a : ℤ} (ha : ∀ᶠ n in 𝒰, (Y n).arithGenus = a)
    (𝒟₁ : SmallDiskStructure X) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Js : V → AlmostComplexStructure E2 X.S) (hJ0 : Js 0 = X.j)
    (hJ : ∀ᶠ v in 𝓝 (0 : V), SmoothJ Js v) (hrep : Represents (range X.marked ∪ nodalPts X) (ksHalf Js hJ.self_of_nhds)) (hag : ∀ᶠ v in 𝓝 (0 : V), 𝒟₁.AgreesOn (Js v)) :
    ∃ (c : ι → PlumbingPar X) (v : ι → V) (ψ : ∀ n, 𝒟₁.Glued (c n) → (Y n).S), Tendsto c 𝒰 (𝓝 0) ∧ Tendsto v 𝒰 (𝓝 0) ∧
      (∀ᶠ n in 𝒰, ∃ (h : 𝒟₁.AgreesOn (Js (v n))) (e : (𝒟₁.glueC (c n) (Js (v n)) h).Iso (Y n)), ∀ p, e.φ p = ψ n p) ∧
      (∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = ψ n (𝒟₁.proj (c n) (p n))) ∧
      ∀ (p : ι → X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 q) → Φ.Lim (fun n => ψ n (𝒟₁.proj (c n) (p n))) q := by
  classical
  -- the members of a uniformizing family
  let α : MarkedSurface (Fin m) := MarkedSurface.ofOrdered X
  have hadm : α.Admissible := MarkedSurface.admissible_ofOrdered X
  have hstα : α.IsStable := MarkedSurface.isStable_of_components hadm fun x hx => hst x (by rw [marks_ofOrdered] at hx; exact hx)
  obtain ⟨F, hF⟩ := hasUniversalFamilies (Fin m) .exponential α hadm hstα
  obtain ⟨o, ψ₀, ho, hψ₀, hl1, hl2⟩ := exists_family_params hm hst Φ ha hF.toIsUniformizing
  have hoff : ∀ x i, X.marked i ∉ F.𝒟.cdisk x 1 := fun x i h =>
    Set.disjoint_left.1 F.off_marks (SmallDiskStructure.mem_union.2 ⟨x, h⟩) (by rw [marks_ofOrdered]; exact mem_range_self i)
  let 𝒟₀ : SmallDiskStructure X :=
    { chart := F.𝒟.chart
      hol := fun x => ⟨(F.𝒟.hol x).smooth, (F.𝒟.hol x).smooth_symm, (F.𝒟.hol x).holo⟩
      mem := F.𝒟.mem
      zero := F.𝒟.zero
      target := F.𝒟.target
      disjoint := F.𝒟.disjoint
      marked := fun x i => by
        rintro ⟨z, hz, h1⟩
        exact hoff x i (h1 ▸ SmallDiskStructure.pt_mem_cdisk (mem_closedBall_zero_iff.1 hz) (mem_closedBall_zero_iff.1 hz)) }
  have hag₀ : ∀ n, 𝒟₀.AgreesOn (F.𝔡.j (o n).1.2) := fun n => F.agreesOn (o n)
  have hc : Tendsto (fun n => F.c .exponential (o n)) 𝒰 (𝓝 (0 : PlumbingPar X)) := by
    have h2 := ((F.continuous_c .exponential).tendsto 0).comp ho
    rwa [show F.c .exponential 0 = 0 from GluingProfile.exponential.par_zero] at h2
  have hv : Tendsto (fun n => (o n).1.2) 𝒰 (𝓝 0) := ((continuous_snd.comp continuous_subtype_val).tendsto (0 : F.O)).comp ho
  have hk : Tendsto (fun n => F.𝔡.j (o n).1.2) 𝒰 (𝓝 X.j) := by
    have h2 := (F.𝔡.smooth 0 F.𝔡.zero_mem).continuousAt.tendsto.comp hv
    rwa [F.𝔡.j_zero] at h2
  -- the change
  let τ : ι → GluePar 𝒟₀ := fun n => (⟨F.𝔡.j (o n).1.2, hag₀ n⟩, F.c .exponential (o n))
  let t₀ : GluePar 𝒟₀ := (⟨X.j, SmallDiskStructure.agreesOn_j⟩, 0)
  have hτ : Tendsto τ 𝒰 (𝓝 t₀) := (tendsto_subtype_rng.2 hk).prodMk_nhds hc
  have hZ : (range X.marked ∪ nodalPts X).Finite := (finite_range _).union (finite_nodalPts X)
  have : Nonempty X.S := inferInstance
  obtain ⟨ν, lam, c', f, hν0, hf0, hg⟩ := exists_isomorphisms_glued (𝒟 := 𝒟₀) (𝒟₁ := 𝒟₁) hZ subset_union_right (fun i => Or.inl (mem_range_self i)) hJ0 hJ hrep hag (t₀ := t₀) rfl rfl
  have hg0 := hg.self_of_nhds
  have hG : ∀ᶠ n in 𝒰, IsGluedGermAt 𝒟₀ 𝒟₁ (range X.marked ∪ nodalPts X) Js ν lam c' f (τ n) := hτ.eventually hg
  have hv' : Tendsto (fun n => ν (τ n)) 𝒰 (𝓝 0) := hν0 ▸ hg0.continuousAt.tendsto.comp hτ
  have hc'0 : ∀ x, (c' t₀).at' x = 0 := fun x => by
    refine (hg0.par (nodeOf x)).trans ?_
    change (0 : PlumbingPar X).1 _ * _ = 0
    exact zero_mul _
  have hc' : Tendsto (fun n => c' (τ n)) 𝒰 (𝓝 0) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)
    have h1 : Tendsto (fun n => lam (τ n) e) 𝒰 (𝓝 (lam t₀ e)) := ((continuous_apply e).tendsto _).comp (hg0.continuousAt_lam.tendsto.comp hτ)
    have h2 : Tendsto (fun n => (F.c .exponential (o n)).1 e) 𝒰 (𝓝 0) := ((continuous_apply e).comp continuous_subtype_val).tendsto (0 : PlumbingPar X) |>.comp hc
    have h3 := h2.mul h1
    rw [zero_mul] at h3
    exact h3.congr' (hG.mono fun n hn => (hn.par e).symm)
  -- the isomorphisms
  have hex : ∀ᶠ n in 𝒰, ∃ (h : 𝒟₁.AgreesOn (Js (ν (τ n)))) (e : (𝒟₁.glueC (c' (τ n)) (Js (ν (τ n))) h).Iso (Y n)), ∀ ζ, e.φ (f (τ n) ζ) = ψ₀ n ζ := by
    filter_upwards [hG, hψ₀] with n h1 ⟨e₀, he₀⟩
    obtain ⟨h, φ, hφ⟩ := h1.iso
    let e₁ : (𝒟₀.glueC (F.c .exponential (o n)) (F.𝔡.j (o n).1.2) (hag₀ n)).Iso (Y n) := ⟨e₀.φ, e₀.1.holo, fun i => by
      have h2 : e₀.φ '' (F.𝒟.proj (F.c .exponential (o n)) '' {X.marked i}) = {(Y n).marked i} := e₀.2 i
      have h3 : e₀.φ (F.𝒟.proj (F.c .exponential (o n)) (X.marked i)) ∈ ({(Y n).marked i} : Set (Y n).S) := h2 ▸ mem_image_of_mem _ (mem_image_of_mem _ (mem_singleton _))
      exact h3, e₀.1.nodes⟩
    refine ⟨h, φ.symm.trans e₁, fun ζ => ?_⟩
    rw [← hφ ζ]
    exact (congrArg e₁.φ (φ.φ.symm_apply_apply ζ)).trans (he₀ ζ)
  let ψ : ∀ n, 𝒟₁.Glued (c' (τ n)) → (Y n).S := fun n =>
    if h : ∃ (h : 𝒟₁.AgreesOn (Js (ν (τ n)))) (e : (𝒟₁.glueC (c' (τ n)) (Js (ν (τ n))) h).Iso (Y n)), ∀ ζ, e.φ (f (τ n) ζ) = ψ₀ n ζ then h.choose_spec.choose.φ else fun _ => Classical.arbitrary _
  have hψ : ∀ n (h : ∃ (h : 𝒟₁.AgreesOn (Js (ν (τ n)))) (e : (𝒟₁.glueC (c' (τ n)) (Js (ν (τ n))) h).Iso (Y n)), ∀ ζ, e.φ (f (τ n) ζ) = ψ₀ n ζ), ψ n = h.choose_spec.choose.φ := fun n h => dif_pos h
  have hψf : ∀ᶠ n in 𝒰, ∀ ζ, ψ n (f (τ n) ζ) = ψ₀ n ζ := hex.mono fun n h ζ => by rw [hψ n h]; exact h.choose_spec.choose_spec ζ
  -- the convergence of points, first form
  have hfwd : ∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = ψ n (𝒟₁.proj (c' (τ n)) (p n)) := fun t q ht => by
    obtain ⟨p, hp, h1⟩ := hl1 t q ht
    have hq := Φ.lim_notMem ht
    obtain ⟨G, g1, g2, g3⟩ := hg0.coreContinuousAt q (fun x h0 => absurd rfl h0) hq
    have h4 : G (t₀, q) = q := by
      obtain ⟨a1, a2⟩ := g3.self_of_nhds
      have a3 : 𝒟₁.proj (c' t₀) (G (t₀, q)) = 𝒟₁.proj (c' t₀) q := a2.trans (hf0 q)
      rcases (SmallDiskStructure.proj_eq_iff a1 (fun x h0 => absurd (hc'0 x) h0)).1 a3 with h | ⟨x, h⟩
      · exact h
      · exact absurd (hc'0 x) h.1
    have h5 : Tendsto (fun n => (τ n, p n)) 𝒰 (𝓝 (t₀, q)) := hτ.prodMk_nhds hp
    refine ⟨fun n => G (τ n, p n), ?_, ?_⟩
    · have := g1.tendsto.comp h5
      rwa [h4] at this
    · filter_upwards [h1, h5.eventually g3, hψf] with n a1 a2 a3
      rw [a1, a2.2, a3]
      rfl
  refine ⟨fun n => c' (τ n), fun n => ν (τ n), ψ, hc', hv', hex.mono fun n h => ⟨h.choose, h.choose_spec.choose, fun p => by rw [hψ n h]⟩, hfwd, ?_⟩
  -- the second form, by the comparison
  let G₀ : ι → Prop := fun n => ∃ (h : 𝒟₁.AgreesOn (Js (ν (τ n)))) (e : (𝒟₁.glueC (c' (τ n)) (Js (ν (τ n))) h).Iso (Y n)), ∀ ζ, e.φ (f (τ n) ζ) = ψ₀ n ζ
  have hG₀ : ∀ᶠ n in 𝒰, G₀ n := hex
  have hkJ : Tendsto (fun n => Js (ν (τ n))) 𝒰 (𝓝 X.j) := by
    rw [← hJ0]; exact (SmoothJ.continuousAt hJ.self_of_nhds).tendsto.comp hv'
  obtain ⟨g, k1, k2⟩ := exists_iso_glued (𝒟₁ := 𝒟₁) hst (Φ.restrict hG₀) (c := fun n => c' (τ n.1)) ((tendsto_sub hG₀).2 hc') (k := fun n => Js (ν (τ n.1))) ((tendsto_sub hG₀).2 hkJ)
    (fun n => n.2.choose) fun n => n.2.choose_spec.choose
  have hgq : ∀ q, q ∉ nodalPts X → g.φ q = q := fun q hq => by
    have h1 := Φ.lim_coord_self hq
    obtain ⟨p, hp, h2⟩ := hfwd _ _ h1
    obtain ⟨p', hp', h3⟩ := k1 (fun n => (Φ.coords q n.1).symm 0) q
      (Φ.lim_congr h1 ((eventually_sub hG₀).1 (Eventually.of_forall fun n => (extAll_val (T := fun n => (Y n).S) (fun n : {n // G₀ n} => (Φ.coords q n.1).symm 0) n).symm)))
    refine (lim_unique_glued (𝒟₁ := 𝒟₁) (c := fun n : {n // G₀ n} => c' (τ n.1)) ((tendsto_sub hG₀).2 hc') (p := fun n => p n.1) hq (fun h => hq ((mem_nodalPts_iso g).1 h)) ((tendsto_sub hG₀).2 hp) hp' ?_).symm
    filter_upwards [(eventually_sub hG₀).2 h2, h3] with n a1 a2
    rw [hψ n.1 n.2] at a1
    exact n.2.choose_spec.choose.φ.injective (a1.symm.trans a2)
  intro p q hq hp
  have h1 := k2 (fun n => p n.1) q hq (by rw [hgq q hq]; exact (tendsto_sub hG₀).2 hp)
  refine Φ.lim_congr h1 ((eventually_sub hG₀).1 (Eventually.of_forall fun n => ?_))
  refine (extAll_val (T := fun n => (Y n).S) (fun n : {n // G₀ n} => n.2.choose_spec.choose.φ (𝒟₁.proj (c' (τ n.1)) (p n.1))) n).trans ?_
  rw [hψ n.1 n.2]

end Change

/-! ## 3. Surfaces without marked points -/

section Unmarked

variable {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface 0}

/-- Marked points of `Y_n` which converge to given marked points of `X`, with given values. -/
theorem exists_marks_tendsto_of (Φ : Degeneration 𝒰 𝒟 Y) {m : ℕ} (μ : Fin m ↪ X.S) (s : Fin m → ∀ n, (Y n).S) (hs : ∀ i, Φ.Lim (s i) (μ i)) :
    ∃ ν : ∀ n, Fin m ↪ (Y n).S, (∀ n i, ν n i ∉ nodalPts (Y n)) ∧ (∀ i, Φ.Lim (fun n => ν n i) (μ i)) ∧ ∀ᶠ n in 𝒰, ∀ i, ν n i = s i n := by
  classical
  have h1 : ∀ᶠ n in 𝒰, (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n) := by
    refine Eventually.and ?_ (eventually_all.2 fun i => Ultrafilter.eventually_not.2 fun hc => Φ.not_lim_of_nodal hc _ (hs i))
    have h2 : ∀ᶠ n in 𝒰, ∀ i j, i ≠ j → s i n ≠ s j n := eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun n hne => absurd hij hne
      · refine (Ultrafilter.eventually_not.2 fun hc => ?_).mono fun n hn _ => hn
        exact hij (μ.injective (Φ.lim_unique (Φ.lim_congr (hs i) hc) (hs j)))
    exact h2.mono fun n hn i j e => by by_contra hne; exact hn i j hne e
  choose ν₀ hν₀ using fun n => exists_embedding_not_nodal (Y n) m
  let ν : ∀ n, Fin m ↪ (Y n).S := fun n => if h : (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n) then ⟨fun i => s i n, h.1⟩ else ν₀ n
  have hν : ∀ n (h : (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n)), ν n = ⟨fun i => s i n, h.1⟩ := fun n h => dif_pos h
  have h3 : ∀ᶠ n in 𝒰, ∀ i, ν n i = s i n := h1.mono fun n hn i => by rw [hν n hn]; rfl
  refine ⟨ν, fun n i => ?_, fun i => Φ.lim_congr (hs i) (h3.mono fun n hn => (hn i).symm), h3⟩
  by_cases h' : (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n)
  · rw [hν n h']; exact h'.2 i
  · rw [show ν n = ν₀ n from dif_neg h']; exact hν₀ n i

/-- **Degenerating surfaces without marked points are glued surfaces with given discs and structures.** Let `R` be a finite set of points of `X`, not empty and outside of the discs, which makes `X`
stable, and let `t_n(z) → z` be given for `z ∈ G ⊆ R`. The isomorphisms of the glued surfaces with `Y_n` map `[z]` to `t_n(z)` for `z ∈ G`. -/
theorem exists_glued_params_of_marks (Φ : Degeneration 𝒰 𝒟 Y) {a : ℤ} (ha : ∀ᶠ n in 𝒰, (Y n).arithGenus = a) {R G : Set X.S} (hR : R.Finite) (hR0 : R.Nonempty)
    (hRd : ∀ x, Disjoint R (𝒟.cdisk x 1)) (hst : ∀ x, ¬ IsUnstableWith X R x) (t : ∀ n, X.S → (Y n).S) (ht : ∀ z ∈ G, Φ.Lim (fun n => t n z) z) (hGR : G ⊆ R)
    (𝒟₁ : SmallDiskStructure X) (hRd₁ : ∀ x, Disjoint R (𝒟₁.cdisk x 1)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Js : V → AlmostComplexStructure E2 X.S)
    (hJ0 : Js 0 = X.j) (hJ : ∀ᶠ v in 𝓝 (0 : V), SmoothJ Js v) (hrep : Represents (R ∪ nodalPts X) (ksHalf Js hJ.self_of_nhds)) (hag : ∀ᶠ v in 𝓝 (0 : V), 𝒟₁.AgreesOn (Js v)) :
    ∃ (c : ι → PlumbingPar X) (v : ι → V) (ψ : ∀ n, 𝒟₁.Glued (c n) → (Y n).S), Tendsto c 𝒰 (𝓝 0) ∧ Tendsto v 𝒰 (𝓝 0) ∧
      (∀ᶠ n in 𝒰, ∃ (h : 𝒟₁.AgreesOn (Js (v n))) (e : (𝒟₁.glueC (c n) (Js (v n)) h).Iso (Y n)), ∀ p, e.φ p = ψ n p) ∧
      (∀ z ∈ G, ∀ᶠ n in 𝒰, ψ n (𝒟₁.proj (c n) z) = t n z) ∧
      (∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = ψ n (𝒟₁.proj (c n) (p n))) ∧
      ∀ (p : ι → X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 q) → Φ.Lim (fun n => ψ n (𝒟₁.proj (c n) (p n))) q := by
  classical
  have := hR.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  let μ : Fin m ↪ X.S := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hr : range μ = R := by
    change range (Subtype.val ∘ e.symm) = R
    rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hμR : ∀ i, μ i ∈ R := fun i => hr ▸ mem_range_self i
  have hm : 0 < m := by
    obtain ⟨z, hz⟩ := hR0
    exact (e ⟨z, hz⟩).pos
  have hRn : ∀ z ∈ R, z ∉ nodalPts X := fun z hz h => Set.disjoint_left.1 (hRd ⟨z, h⟩) hz (SmallDiskStructure.self_mem_cdisk ⟨z, h⟩ zero_le_one)
  have h : ∀ i, μ i ∉ nodalPts X := fun i => hRn _ (hμR i)
  let s : Fin m → ∀ n, (Y n).S := fun i n => if μ i ∈ G then t n (μ i) else (Φ.coords (μ i) n).symm 0
  have hs : ∀ i, Φ.Lim (s i) (μ i) := fun i => by
    by_cases hi : μ i ∈ G
    · exact Φ.lim_congr (ht _ hi) (Eventually.of_forall fun n => (if_pos hi).symm)
    · exact Φ.lim_congr (Φ.lim_coord_self (h i)) (Eventually.of_forall fun n => (if_neg hi).symm)
  obtain ⟨ν, hν, hl, hνs⟩ := exists_marks_tendsto_of Φ μ s hs
  have h' : ∀ x i, μ i ∉ 𝒟.cdisk x 1 := fun x i hx => Set.disjoint_left.1 (hRd x) (hμR i) hx
  have h₁' : ∀ x i, μ i ∉ 𝒟₁.cdisk x 1 := fun x i hx => Set.disjoint_left.1 (hRd₁ x) (hμR i) hx
  have hst' : ∀ x, ¬ (withMarks X μ h).IsUnstableComponent x := fun x hx => hst x (by
    have h2 : IsUnstableWith X (range μ) x := hx
    rwa [hr] at h2)
  obtain ⟨c, v, ψ, h1, h2, h3, h4, h5⟩ := exists_glued_params hm hst' (degenWithMarks (h := h) (h' := h') Φ ν hν hl) (a := a) ha (disksWithMarks (h := h) 𝒟₁ h₁') Js hJ0 hJ
    (by rw [← hr] at hrep; exact ⟨hrep.ker, hrep.inj, hrep.surj⟩) hag
  refine ⟨c, v, ψ, h1, h2, h3.mono fun n ⟨h, e, he⟩ => ⟨h, ⟨e.φ, e.holo, fun i => i.elim0, e.nodes⟩, he⟩, fun z hz => ?_, h4, h5⟩
  obtain ⟨i, rfl⟩ : z ∈ range μ := hr ▸ hGR hz
  filter_upwards [h3, hνs] with n ⟨_, e, he⟩ hn
  refine (he _).symm.trans ((e.marked i).trans ((hn i).trans (if_pos hz)))

end Unmarked

end SFT

import GWMemoir.General.DomainFamilyTwist
import GWMemoir.General.DomainFamilyUniquenessLocal
import GWMemoir.General.DomainFamilyGluedIsomorphisms

/-!
# Isomorphisms of glued surfaces near the identity: lifts and necks

This file is part of the proof of Theorem 2.13 of H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold
Theory I: The Polyfolds of Gromov–Witten Theory*.  Let `φ_n : (S_{c_n}, k_n) → (S_{c'_n}, k'_n)` be isomorphisms with
`c_n, c'_n → 0` which converge to the identity locally uniformly away from the nodal points.  The maps `φ_n` have lifts
`S → S` which are holomorphic and close to the identity near every point which is not nodal, and `φ_n` maps the thin neck
at a nodal point to the neck at the same nodal point.  In the coordinates of the neck the distance of `φ_n` to the
identity is estimated by the distance on the boundary circles.

## Main definitions and results

* `IsoSeq`: sequences of isomorphisms; `IsoSeq.NearId`: convergence to the identity; `IsoSeq.lift`: the lifts.
* `IsoSeq.NearId.tendsto_lift`, `eventually_unique`, `eventually_intertwines`, `eventually_map_nhds`.
* **`IsoSeq.NearId.symm`**: the inverse maps converge to the identity.
* `IsoSeq.NearId.exists_neck`, `eventually_zero_iff`: the necks.
* **`IsoSeq.NearId.neck_estimate`**: the estimate in the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

/-- A property near `(𝒰, p)` holds near all the points near `(𝒰, p)`. -/
lemma eventually_near_nhds {ι M : Type} [TopologicalSpace M] {l : Filter ι} {p : M} {P : ι × M → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 p, P z) : ∀ᶠ z : ι × M in l ×ˢ 𝓝 p, ∀ᶠ y in 𝓝 z.2, P (z.1, y) := by
  obtain ⟨p₁, h1, p₂, h2, h3⟩ := eventually_prod_iff.1 h
  refine eventually_prod_iff.2 ⟨p₁, h1, fun y => ∀ᶠ y' in 𝓝 y, p₂ y', h2.eventually_nhds, fun a b hb => ?_⟩
  exact hb.mono fun y' hy' => h3 a hy'

/-- Compactness, for families over a filter. -/
lemma eventually_forall_of_compact {ι M : Type} [TopologicalSpace M] {l : Filter ι} {K : Set M} (hK : IsCompact K)
    {P : ι × M → Prop} (h : ∀ p ∈ K, ∀ᶠ z in l ×ˢ 𝓝 p, P z) : ∀ᶠ n in l, ∀ p ∈ K, P (n, p) := by
  have h1 : {z | P z} ∈ l ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨p₁, h1, p₂, h2, h3⟩ := eventually_prod_iff.1 (show ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z from h1)
  exact h1.mono fun n hn p hp => h3 hn (h2.self_of_nhdsSet p hp)

section Proj

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {p : X.S}
  {k : AlmostComplexStructure E2 X.S}

private lemma intertwines_proj' (hk : 𝒟.AgreesOn k) (hp : p ∈ 𝒟.dom c) :
    Intertwines k (gluedJ (c := c) hk) (𝒟.proj c) p :=
  ⟨(𝒟.plumb c).dproj p, (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hp).hasMFDerivAt,
    fun v => proj_holo hk hp v⟩

private lemma immersive_proj' (hp : p ∈ 𝒟.dom c) : Immersive (𝒟.proj c) p :=
  ⟨(𝒟.plumb c).dproj p, (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb c) hp).hasMFDerivAt,
    (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hp).1⟩

end Proj

/-! ## 1. Sequences of isomorphisms and their lifts -/

/-- **A sequence of isomorphisms** `φ_n : (S_{c_n}, k_n) → (S_{c'_n}, k'_n)` of glued surfaces. -/
structure IsoSeq {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (ι : Type) where
  c : ι → PlumbingPar X
  c' : ι → PlumbingPar X
  k : ι → AlmostComplexStructure E2 X.S
  k' : ι → AlmostComplexStructure E2 X.S
  hk : ∀ n, 𝒟.AgreesOn (k n)
  hk' : ∀ n, 𝒟.AgreesOn (k' n)
  φ : ∀ n, (𝒟.glueC (c n) (k n) (hk n)).Iso (𝒟.glueC (c' n) (k' n) (hk' n))

namespace IsoSeq

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {ι : Type} (A : IsoSeq 𝒟 ι)

/-- The inverse isomorphisms. -/
def symm : IsoSeq 𝒟 ι where
  c := A.c'
  c' := A.c
  k := A.k'
  k' := A.k
  hk := A.hk'
  hk' := A.hk
  φ n := (A.φ n).symm

/-- **The isomorphisms converge to the identity** away from the nodal points. -/
structure NearId (l : Filter ι) : Prop where
  par : Tendsto A.c l (𝓝 0)
  par' : Tendsto A.c' l (𝓝 0)
  near : ∀ p, p ∉ nodalPts X → ∀ U ∈ 𝓝 p, ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p,
    ∃ q ∈ U, q ∈ 𝒟.dom (A.c' z.1) ∧ (A.φ z.1).φ (𝒟.proj (A.c z.1) z.2) = 𝒟.proj (A.c' z.1) q

/-- A metric of the surface. -/
@[reducible] private def met (X : NodalSurface m) : MetricSpace X.S :=
  have : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  TopologicalSpace.metrizableSpaceMetric X.S

private lemma exists_nearest (n : ι) (y : X.S) : ∃ q ∈ 𝒟.lifts (A.c' n) ((A.φ n).φ (𝒟.proj (A.c n) y)),
    ∀ q' ∈ 𝒟.lifts (A.c' n) ((A.φ n).φ (𝒟.proj (A.c n) y)), (met X).dist y q ≤ 2 * (met X).dist y q' := by
  let _ := met X
  change ∃ q ∈ _, ∀ q' ∈ _, dist y q ≤ 2 * dist y q'
  set L := 𝒟.lifts (A.c' n) ((A.φ n).φ (𝒟.proj (A.c n) y))
  have hL : L.Nonempty := lifts_nonempty _
  by_cases h0 : infDist y L = 0
  · obtain ⟨p, hp⟩ := hL
    by_cases h1 : y ∈ L
    · exact ⟨y, h1, fun q' _ => by rw [dist_self]; positivity⟩
    · have hf : L.Finite := by
        have e : L = {q | q = p ∨ ∃ x, 𝒟.RelAt (A.c' n) x p q} := by
          have := lifts_proj (𝒟 := 𝒟) hp.1
          rw [hp.2] at this; exact this
        rw [e]
        refine ((finite_singleton p).union (finite_range fun x => 𝒟.trans (A.c' n) x p)).subset ?_
        rintro q (rfl | ⟨x, hx⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx.eq_trans.symm⟩
      exact absurd ((hf.isClosed.mem_iff_infDist_zero ⟨p, hp⟩).2 h0) h1
  · have h1 : 0 < infDist y L := lt_of_le_of_ne infDist_nonneg (Ne.symm h0)
    obtain ⟨q, hq, h2⟩ := (infDist_lt_iff hL).1 (show infDist y L < 2 * infDist y L by linarith)
    exact ⟨q, hq, fun q' hq' => h2.le.trans (by linarith [infDist_le_dist_of_mem (x := y) hq'])⟩

/-- **The lifts of the maps**: a lift of `φ_n[y]` which is close to `y`. -/
def lift (n : ι) (y : X.S) : X.S := (A.exists_nearest n y).choose

variable {A} {l : Filter ι} {n : ι} {p y : X.S}

lemma lift_mem : A.lift n y ∈ 𝒟.dom (A.c' n) := (A.exists_nearest n y).choose_spec.1.1

variable (A n y) in
/-- The projection near the lift. -/
def eLift : OpenPartialHomeomorph X.S (𝒟.Glued (A.c' n)) :=
  GluingRel.loc (G := 𝒟.plumb (A.c' n)) (lift_mem (A := A) (n := n) (y := y))

lemma proj_lift : 𝒟.proj (A.c' n) (A.lift n y) = (A.φ n).φ (𝒟.proj (A.c n) y) :=
  (A.exists_nearest n y).choose_spec.1.2

namespace NearId

/-- The lifts converge to the identity. -/
theorem tendsto_lift (h : A.NearId l) (hp : p ∉ nodalPts X) :
    Tendsto (fun z : ι × X.S => A.lift z.1 z.2) (l ×ˢ 𝓝 p) (𝓝 p) := by
  let _ := met X
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.near p hp _ (ball_mem_nhds p (show 0 < ε / 8 by positivity)),
    tendsto_snd.eventually (ball_mem_nhds p (show 0 < ε / 8 by positivity))] with z ⟨q, h1, h2, h3⟩ h4
  have h5 : dist z.2 (A.lift z.1 z.2) ≤ 2 * dist z.2 q := (A.exists_nearest z.1 z.2).choose_spec.2 q ⟨h2, h3.symm⟩
  rw [mem_ball] at h1
  have h6 := dist_triangle_right z.2 q p
  have h7 := dist_triangle_left (A.lift z.1 z.2) p z.2
  linarith

lemma eventually_dom {c : ι → PlumbingPar X} (hc : Tendsto c l (𝓝 0)) (hp : p ∉ nodalPts X) :
    ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, z.2 ∈ 𝒟.dom (c z.1) := by
  have h1 : p ∈ 𝒟.dom (0 : PlumbingPar X) := fun x hx => absurd rfl hx
  have h2 := eventually_mem_dom (𝒟 := 𝒟) h1 hp
  rw [nhds_prod_eq] at h2
  exact (hc.prodMap tendsto_id).eventually h2

/-- The lifts are unique. -/
theorem eventually_unique (h : A.NearId l) (hp : p ∉ nodalPts X) :
    ∃ U ∈ 𝓝 p, ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, A.lift z.1 z.2 ∈ U ∧ ∀ q ∈ U, q ∈ 𝒟.dom (A.c' z.1) →
      𝒟.proj (A.c' z.1) q = (A.φ z.1).φ (𝒟.proj (A.c z.1) z.2) → q = A.lift z.1 z.2 := by
  have h1 := 𝒟.eventually_lift_unique p
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, h2⟩ : ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U, ∀ c : PlumbingPar X, a ∈ 𝒟.dom c → b ∈ 𝒟.dom c →
      𝒟.proj c a = 𝒟.proj c b → a = b := by
    obtain ⟨U, hU, h2⟩ := (𝓝 p).basis_sets.prod_self.mem_iff.1 h1
    exact ⟨U, hU, fun a ha b hb => h2 (show (a, b) ∈ U ×ˢ U from ⟨ha, hb⟩)⟩
  refine ⟨U, hU, ?_⟩
  filter_upwards [(h.tendsto_lift hp).eventually hU] with z hz
  exact ⟨hz, fun q hq hqd hqe => h2 q hq _ hz (A.c' z.1) hqd lift_mem (hqe.trans proj_lift.symm)⟩

/-- **The local form of the lifts.** -/
theorem eventually_local (h : A.NearId l) (hp : p ∉ nodalPts X) :
    ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, z.2 ∈ 𝒟.dom (A.c z.1) ∧ A.lift z.1 =ᶠ[𝓝 z.2] fun y =>
      (A.eLift z.1 z.2).symm ((A.φ z.1).φ (𝒟.proj (A.c z.1) y)) := by
  obtain ⟨U, hU, h1⟩ := h.eventually_unique hp
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
  filter_upwards [eventually_near_nhds h1, eventually_dom h.par hp, (h.tendsto_lift hp).eventually (hV.mem_nhds hpV)]
    with z h2 h3 h4
  refine ⟨h3, ?_⟩
  set q := A.lift z.1 z.2 with hq
  let e := A.eLift z.1 z.2
  have h5 : ContinuousAt (fun y => (A.φ z.1).φ (𝒟.proj (A.c z.1) y)) z.2 :=
    (A.φ z.1).φ.continuous.continuousAt.comp
      (GluingRel.mdifferentiableAt_proj (G := 𝒟.plumb (A.c z.1)) h3).continuousAt
  have h6 : (A.φ z.1).φ (𝒟.proj (A.c z.1) z.2) ∈ e.target := by
    rw [← proj_lift]; exact GluingRel.mem_loc_target (G := 𝒟.plumb (A.c' z.1)) lift_mem
  have h7 : ContinuousAt (fun y => e.symm ((A.φ z.1).φ (𝒟.proj (A.c z.1) y))) z.2 :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm h6) h5
  have h8 : e.symm ((A.φ z.1).φ (𝒟.proj (A.c z.1) z.2)) = q := by
    rw [← proj_lift]; exact GluingRel.loc_symm_proj (G := 𝒟.plumb (A.c' z.1)) lift_mem
  filter_upwards [h2, h5.eventually (e.open_target.mem_nhds h6),
    h7.eventually (hV.mem_nhds (by beta_reduce; rw [h8]; exact h4))] with y a1 a2 a3
  exact (a1.2 _ (hVU a3) (GluingRel.loc_source_subset (G := 𝒟.plumb (A.c' z.1)) lift_mem (e.map_target a2))
    (GluingRel.proj_loc_symm (G := 𝒟.plumb (A.c' z.1)) lift_mem a2)).symm

/-- **The lifts are holomorphic.** -/
theorem eventually_intertwines (h : A.NearId l) (hp : p ∉ nodalPts X) :
    ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, Intertwines (A.k z.1) (A.k' z.1) (A.lift z.1) z.2 := by
  filter_upwards [h.eventually_local hp] with z ⟨h1, h2⟩
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (A.lift z.1) z.2 := by
    have a1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (A.eLift z.1 z.2).symm (𝒟.proj (A.c' z.1) (A.lift z.1 z.2)) :=
      GluingRel.contMDiffAt_loc_symm (G := 𝒟.plumb (A.c' z.1)) (p := A.lift z.1 z.2) lift_mem
    rw [proj_lift] at a1
    have a2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (𝒟.proj (A.c z.1)) z.2 :=
      GluingRel.contMDiffAt_proj (G := 𝒟.plumb (A.c z.1)) h1
    have a3 := (A.φ z.1).φ.contMDiffAt.comp z.2 a2
    exact (a1.comp z.2 a3).congr_of_eventuallyEq h2
  refine Intertwines.cancel (χ := 𝒟.proj (A.c' z.1)) ?_ (intertwines_proj' (A.hk' z.1) lift_mem)
    (immersive_proj' lift_mem) (hs.mdifferentiableAt (by simp))
  have h3 : Intertwines (gluedJ (c := A.c z.1) (A.hk z.1)) (gluedJ (c := A.c' z.1) (A.hk' z.1)) (A.φ z.1).φ
      (𝒟.proj (A.c z.1) z.2) :=
    ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (A.φ z.1).φ _, ((A.φ z.1).φ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt,
      fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) ((A.φ z.1).holo _)⟩
  exact (h3.comp (intertwines_proj' (A.hk z.1) h1)).congr (Eventually.of_forall fun y => proj_lift)

/-- The lifts are local homeomorphisms. -/
theorem eventually_map_nhds (h : A.NearId l) (hp : p ∉ nodalPts X) :
    ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, (𝓝 z.2).map (A.lift z.1) = 𝓝 (A.lift z.1 z.2) := by
  filter_upwards [h.eventually_local hp] with z ⟨h1, h2⟩
  have ht : 𝒟.proj (A.c' z.1) (A.lift z.1 z.2) ∈ (A.eLift z.1 z.2).target :=
    GluingRel.mem_loc_target (G := 𝒟.plumb (A.c' z.1)) (p := A.lift z.1 z.2) lift_mem
  have h3 := (A.eLift z.1 z.2).symm.map_nhds_eq ht
  have h5 : (A.eLift z.1 z.2).symm (𝒟.proj (A.c' z.1) (A.lift z.1 z.2)) = A.lift z.1 z.2 :=
    GluingRel.loc_symm_proj (G := 𝒟.plumb (A.c' z.1)) lift_mem
  rw [h5, proj_lift] at h3
  have h4 : (𝓝 (𝒟.proj (A.c z.1) z.2)).map (A.φ z.1).φ = 𝓝 ((A.φ z.1).φ (𝒟.proj (A.c z.1) z.2)) :=
    (A.φ z.1).φ.toHomeomorph.map_nhds_eq _
  have h6 : (𝓝 z.2).map (𝒟.proj (A.c z.1)) = 𝓝 (𝒟.proj (A.c z.1) z.2) :=
    GluingRel.map_nhds_proj (G := 𝒟.plumb (A.c z.1)) h1
  rw [Filter.map_congr h2, ← h3, ← h4, ← h6, Filter.map_map, Filter.map_map]
  rfl

/-- **Local surjectivity**: the inverse isomorphisms converge to the identity, too. -/
theorem symm (h : A.NearId l) : A.symm.NearId l := by
  refine ⟨h.par', h.par, fun p hp U hU => ?_⟩
  obtain ⟨χ, hχ, hpχ⟩ := exists_holChart X X.j p
  -- a closed disc
  have h1 : ∀ᶠ y in 𝓝 p, y ∈ U ∧ y ∉ nodalPts X ∧ y ∈ χ.source := by
    filter_upwards [hU, (finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hp, χ.open_source.mem_nhds hpχ]
      with y a1 a2 a3 using ⟨a1, a2, a3⟩
  have h2 := χ.continuousAt_symm (χ.map_source hpχ)
  rw [ContinuousAt, χ.left_inv hpχ] at h2
  obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (h2.eventually h1)
    (χ.open_target.mem_nhds (χ.map_source hpχ)))
  set K := χ.symm '' closedBall (χ p) r with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (χ.continuousOn_symm.mono fun z hz => (h3 hz).2)
  have hKn : ∀ y ∈ K, y ∈ U ∧ y ∉ nodalPts X ∧ y ∈ χ.source := by
    rintro _ ⟨z, hz, rfl⟩; exact (h3 hz).1
  have hpK : p ∈ K := ⟨χ p, mem_closedBall_self hr.le, χ.left_inv hpχ⟩
  -- the lifts on the disc
  have h4 : ∀ᶠ n in l, ∀ y ∈ K, A.lift n y ∈ χ.source ∧ ‖χ (A.lift n y) - χ y‖ < r / 4 ∧
      (𝓝 y).map (A.lift n) = 𝓝 (A.lift n y) ∧ y ∈ 𝒟.dom (A.c n) := by
    refine eventually_forall_of_compact hKc (P := fun z : ι × X.S => A.lift z.1 z.2 ∈ χ.source ∧
      ‖χ (A.lift z.1 z.2) - χ z.2‖ < r / 4 ∧ (𝓝 z.2).map (A.lift z.1) = 𝓝 (A.lift z.1 z.2) ∧
        z.2 ∈ 𝒟.dom (A.c z.1)) fun y hy => ?_
    obtain ⟨-, hyn, hyχ⟩ := hKn y hy
    have a1 := h.tendsto_lift hyn
    have a2 : Tendsto (fun z : ι × X.S => ‖χ (A.lift z.1 z.2) - χ z.2‖) (l ×ˢ 𝓝 y) (𝓝 0) := by
      have := (((χ.continuousAt hyχ).tendsto.comp a1).sub ((χ.continuousAt hyχ).tendsto.comp tendsto_snd)).norm
      rwa [sub_self, norm_zero] at this
    filter_upwards [a1.eventually (χ.open_source.mem_nhds hyχ), a2.eventually (gt_mem_nhds (show 0 < r / 4 by positivity)),
      h.eventually_map_nhds hyn, eventually_dom h.par hyn] with z b1 b2 b3 b4 using ⟨b1, b2, b3, b4⟩
  set T := χ.symm '' ball (χ p) (r / 2) with hT
  have hbs : ball (χ p) (r / 2) ⊆ closedBall (χ p) r := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hTo : IsOpen T := χ.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (h3 (hbs hz)).2
  have hpT : p ∈ T := ⟨χ p, mem_ball_self (by positivity), χ.left_inv hpχ⟩
  have hTc : IsPreconnected T := (convex_ball _ _).isPreconnected.image _
    (χ.continuousOn_symm.mono fun z hz => (h3 (hbs hz)).2)
  have key : ∀ᶠ n in l, T ⊆ A.lift n '' K := by
    filter_upwards [h4] with n hn
    set B := χ.symm '' ball (χ p) r with hB
    have hBK : B ⊆ K := image_mono ball_subset_closedBall
    have hBo : IsOpen B := χ.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (h3 (ball_subset_closedBall hz)).2
    have c1 : IsOpen (A.lift n '' B) := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← (hn y (hBK hy)).2.2.1]
      exact image_mem_map (hBo.mem_nhds hy))
    have c2 : IsCompact (A.lift n '' K) := hKc.image_of_continuousOn fun y hy =>
      (show ContinuousAt (A.lift n) y from (hn y hy).2.2.1.le).continuousWithinAt
    refine (hTc.subset_left_of_subset_union (v := (A.lift n '' K)ᶜ) c1 c2.isClosed.isOpen_compl
      (disjoint_left.2 fun q h1 h2 => h2 (image_mono hBK h1)) (fun q hq => ?_) ?_).trans (image_mono hBK)
    · by_cases hqK : q ∈ A.lift n '' K
      · left
        obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hqK
        refine ⟨_, ⟨z, ?_, rfl⟩, rfl⟩
        obtain ⟨w, hw, hwe⟩ := hq
        have d1 := (hn _ ⟨z, hz, rfl⟩).2.1
        rw [← hwe, χ.right_inv (h3 (hbs hw)).2, χ.right_inv (h3 hz).2] at d1
        rw [mem_ball, dist_eq_norm] at hw ⊢
        calc ‖z - χ p‖ = ‖(w - χ p) - (w - z)‖ := by congr 1; ring
          _ ≤ ‖w - χ p‖ + ‖w - z‖ := norm_sub_le _ _
          _ < r := by linarith
      · exact Or.inr hqK
    · obtain ⟨d1, d2, -⟩ := hn p hpK
      refine ⟨A.lift n p, ⟨χ (A.lift n p), ?_, χ.left_inv d1⟩, ⟨p, ⟨χ p, mem_ball_self hr, χ.left_inv hpχ⟩, rfl⟩⟩
      rw [mem_ball, dist_eq_norm]; linarith
  refine eventually_prod_iff.2 ⟨_, key.and h4, fun q => q ∈ T, hTo.mem_nhds hpT, fun {n} hn q hq => ?_⟩
  obtain ⟨y, hy, hyq⟩ := hn.1 hq
  refine ⟨y, (hKn y hy).1, (hn.2 y hy).2.2.2, ?_⟩
  change (A.φ n).symm.φ (𝒟.proj (A.c' n) q) = 𝒟.proj (A.c n) y
  rw [← hyq, proj_lift, NodalSurface.Iso.symm_apply_apply]

end NearId

/-! ## 2. The necks -/

section Neck

/-- The parameters of the family over `ι ∪ {∞}`; the limit is `0`. -/
def extC (c : ι → PlumbingPar X) : Option ι → PlumbingPar X
  | none => 0
  | some n => c n

variable (A) in
/-- The family of maps over `ι ∪ {∞}`; the limit is the identity. -/
def extMap : ∀ t : Option ι, 𝒟.Glued (extC A.c t) → 𝒟.Glued (extC A.c' t)
  | none => id
  | some n => (A.φ n).φ

/-- The topology of `ι ∪ {∞}` for which the neighbourhoods of `∞` are the sets of the filter. -/
@[reducible] def limTop (l : Filter ι) : TopologicalSpace (Option ι) := nhdsAdjoint none (l.map some)

lemma nhds_limTop (l : Filter ι) : @nhds _ (limTop l) none = pure none ⊔ l.map some := nhds_nhdsAdjoint_same _ _

lemma eventually_limTop {l : Filter ι} {P : Option ι → Prop} :
    (∀ᶠ t in @nhds _ (limTop l) none, P t) ↔ P none ∧ ∀ᶠ n in l, P (some n) := by
  rw [nhds_limTop, eventually_sup, eventually_pure, eventually_map]

lemma eventually_limTop_prod {l : Filter ι} {p : X.S} {P : Option ι × X.S → Prop} (h0 : ∀ᶠ y in 𝓝 p, P (none, y))
    (h1 : ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, P (some z.1, z.2)) :
    ∀ᶠ z in @nhds _ (@instTopologicalSpaceProd _ _ (limTop l) _) (none, p), P z := by
  let _ := limTop l
  rw [nhds_prod_eq, nhds_limTop, sup_prod, eventually_sup]
  refine ⟨?_, ?_⟩
  · rw [pure_prod, eventually_map]; exact h0
  · have : (l.map some) ×ˢ 𝓝 p = (l ×ˢ 𝓝 p).map (Prod.map some id) := by
      rw [← Filter.prod_map_map_eq', Filter.map_id]
    rw [this, eventually_map]; exact h1

namespace NearId

lemma coreContinuousAt (h : A.NearId l) :
    @CoreContinuousAt _ _ X X (Option ι) (limTop l) 𝒟 𝒟 (extC A.c) (extC A.c') (extMap A) none := by
  let _ := limTop l
  intro p _ hn
  refine ⟨fun z => z.1.elim z.2 fun n => A.lift n z.2, ?_, hn, ?_⟩
  · intro U hU
    exact eventually_limTop_prod (P := fun z => z.1.elim z.2 (fun n => A.lift n z.2) ∈ U) hU
      ((h.tendsto_lift hn).eventually hU)
  · refine eventually_limTop_prod (Eventually.of_forall fun y => ⟨fun x hx => absurd rfl hx, rfl⟩)
      (Eventually.of_forall fun z => ⟨lift_mem, proj_lift⟩)

/-- The isomorphisms with the identity as limit are a continuous family. -/
theorem isoFamilyAt (h : A.NearId l) : @IsoFamilyAt _ X X (Option ι) (limTop l) 𝒟 𝒟 (extC A.c) (extC A.c')
    (extMap A) (extMap A.symm) none := by
  let _ := limTop l
  have hc : ∀ c : ι → PlumbingPar X, Tendsto c l (𝓝 0) → ContinuousAt (extC c) none := fun c hc U hU =>
    eventually_limTop.2 ⟨mem_of_mem_nhds hU, hc.eventually hU⟩
  refine ⟨hc _ h.par, hc _ h.par', h.coreContinuousAt, h.symm.coreContinuousAt, ?_, ?_⟩
  · refine eventually_limTop.2 ⟨⟨X.j, fun _ _ _ => rfl, X.j, fun _ _ _ => rfl, NodalSurface.Iso.refl _, fun _ => rfl⟩,
      Eventually.of_forall fun n => ⟨A.k n, A.hk n, A.k' n, A.hk' n, A.φ n, fun _ => rfl⟩⟩
  · exact eventually_limTop.2 ⟨fun _ => rfl, Eventually.of_forall fun n ζ => (A.φ n).symm_apply_apply ζ⟩

/-- **The image of a thin neck** lies in the neck at the same nodal point. -/
theorem exists_neck (h : A.NearId l) (x : nodalPts X) : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ > 0, ρ ≤ ρ₀ → ∀ᶠ n in l,
    ∀ w : ℂ, ‖w‖ < ρ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ < ‖w‖) → 𝒟.pt x w ∈ 𝒟.dom (A.c n) ∧
      (A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x w)) ∈ (𝒟.annulusChart (A.c' n) x).source := by
  let _ := limTop l
  obtain ⟨ρ₀, hρ₀, h1⟩ := h.isoFamilyAt.exists_neck_image (x := x) (y := x) rfl
    (mem_annulusChart_iff.2 ⟨x.1, fun x hx => absurd rfl hx, self_mem_disk x one_pos, rfl⟩)
  exact ⟨ρ₀, hρ₀, (h1 ρ₀ hρ₀ le_rfl).1, fun ρ hρ hle => (eventually_limTop.1 (h1 ρ hρ hle).2).2⟩

/-- `c_x = 0` iff `c'_x = 0`. -/
theorem eventually_zero_iff (h : A.NearId l) (x : nodalPts X) :
    ∀ᶠ n in l, (A.c n).at' x = 0 ↔ (A.c' n).at' x = 0 := by
  let _ := limTop l
  exact (eventually_limTop.1 (h.isoFamilyAt.at_eq_zero_iff (x := x) (y := x) rfl rfl rfl)).2

end NearId

/-- The map in the coordinate of the neck at `x`. -/
def neckF (A : IsoSeq 𝒟 ι) (n : ι) (x : nodalPts X) (w : ℂ) : ℂ :=
  𝒟.annulusChart (A.c' n) x ((A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x w)))

namespace NearId

/-- **The estimate in the necks.**  If `φ_n` is `δ_n`-close to the identity on the circles `|w| = ρ` in the discs at `x`
and at its partner, then it is `6 δ_n`-close to the identity in the neck between these circles. -/
theorem neck_estimate (h : A.NearId l) (x : nodalPts X) : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ > 0, ρ < ρ₀ → ∀ δ : ι → ℝ,
    (∀ᶠ n in l, 0 ≤ δ n ∧ δ n ≤ 1 / 4) →
    (∀ᶠ n in l, ∀ w : ℂ, ‖w‖ = ρ → ‖𝒟.chart x (A.lift n (𝒟.pt x w)) - w‖ ≤ δ n * ‖w‖) →
    (∀ᶠ n in l, ∀ w : ℂ, ‖w‖ = ρ → ‖𝒟.chart (partner x) (A.lift n (𝒟.pt (partner x) w)) - w‖ ≤ δ n * ‖w‖) →
    ∀ᶠ n in l, ∀ w : ℂ, ‖w‖ ≤ ρ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ ≤ ‖w‖) → 𝒟.pt x w ∈ 𝒟.dom (A.c n) ∧
      (A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x w)) ∈ (𝒟.annulusChart (A.c' n) x).source ∧ ‖A.neckF n x w - w‖ ≤ 6 * δ n * ‖w‖ := by
  obtain ⟨ρ₁, hρ₁, hρ₁1, h1⟩ := h.exists_neck x
  obtain ⟨ρ₂, hρ₂, hρ₂1, h2⟩ := h.exists_neck (partner x)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, (min_le_left _ _).trans_lt hρ₁1, fun ρ hρ hle δ hδ e1 e2 => ?_⟩
  have hle1 := hle.trans_le (min_le_left _ _)
  have hle2 := hle.trans_le (min_le_right _ _)
  have hρ1 : ρ < 1 := hle1.trans hρ₁1
  -- the lifts on the circles
  have hcirc : ∀ y : nodalPts X, ∀ᶠ n in l, ∀ w : ℂ, ‖w‖ = ρ → A.lift n (𝒟.pt y w) ∈ 𝒟.disk y 1 := fun y => by
    have a1 : IsCompact (𝒟.pt y '' sphere 0 ρ) := (isCompact_sphere _ _).image_of_continuousOn fun w hw =>
      (contMDiffAt_pt (by rw [mem_sphere_zero_iff_norm.1 hw]; exact hρ1.le)).continuousAt.continuousWithinAt
    have a2 := eventually_forall_of_compact a1 (l := l) (P := fun z => A.lift z.1 z.2 ∈ 𝒟.disk y 1) (by
      rintro _ ⟨w, hw, rfl⟩
      have hw' := mem_sphere_zero_iff_norm.1 hw
      refine (h.tendsto_lift fun hn => ?_).eventually ((isOpen_disk y 1).mem_nhds
        (pt_mem_disk (by rw [hw']; exact hρ1.le) (by rw [hw']; exact hρ1)))
      have e := eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨_, hn⟩) (x := y)
        (pt_mem_cdisk (by rw [hw']; exact hρ1.le) (by rw [hw']; exact hρ1.le))
      have e2 : 𝒟.chart y (𝒟.pt y w) = 𝒟.chart y y.1 := congrArg (fun u => 𝒟.chart y u.1) e
      rw [𝒟.zero, chart_pt (by rw [hw']; exact hρ1.le)] at e2
      rw [e2, norm_zero] at hw'; exact hρ.ne hw')
    exact a2.mono fun n hn w hw => hn _ ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
  have hsmall : ∀ᶠ n in l, ‖(A.c n).at' x‖ < ρ * ρ := by
    have a1 : Tendsto (fun n => ‖(A.c n).at' x‖) l (𝓝 0) := by
      have := ((PlumbingPar.continuous_at' x).tendsto (0 : PlumbingPar X)).comp h.par
      simpa using this.norm
    exact a1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1 ρ₁ hρ₁ le_rfl, h2 ρ₂ hρ₂ le_rfl, hδ, e1, e2, hcirc x, hcirc (partner x), hsmall,
    h.eventually_zero_iff x] with n a1 a2 ⟨d0, d1⟩ a3 a4 a5 a6 a7 a8
  have hcirc1 : ∀ y : nodalPts X, ∀ w : ℂ, ‖w‖ = ρ → A.lift n (𝒟.pt y w) ∈ 𝒟.disk y 1 →
      A.neckF n y w = 𝒟.chart y (A.lift n (𝒟.pt y w)) := fun y w _ hw => by
    rw [neckF, ← proj_lift, annulusChart_proj lift_mem hw]
  have b1 : ∀ w : ℂ, ‖w‖ ≤ ρ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ ≤ ‖w‖) → 𝒟.pt x w ∈ 𝒟.dom (A.c n) ∧
      (A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x w)) ∈ (𝒟.annulusChart (A.c' n) x).source := fun w hw hw' =>
    a1 w (hw.trans_lt hle1) fun h0 => (div_lt_div_of_pos_left (norm_pos_iff.2 h0) hρ hle1).trans_le (hw' h0)
  -- the map is holomorphic
  have b2 : ∀ w : ℂ, ‖w‖ ≤ ρ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ ≤ ‖w‖) →
      DifferentiableAt ℂ (A.neckF n x) w := fun w hw hw' => by
    have hsrc : ∀ v : ℂ, ‖v‖ < ρ₁ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ₁ < ‖v‖) →
        v ∈ (𝒟.annulusChart (A.c n) x).target ∧ (𝒟.annulusChart (A.c n) x).symm v = 𝒟.proj (A.c n) (𝒟.pt x v) :=
      fun v hv hv' => by
        have hv1 := hv.trans hρ₁1
        have c1 : 𝒟.proj (A.c n) (𝒟.pt x v) ∈ (𝒟.annulusChart (A.c n) x).source :=
          mem_annulusChart_iff.2 ⟨_, (a1 v hv hv').1, pt_mem_disk hv1.le hv1, rfl⟩
        have c2 : 𝒟.annulusChart (A.c n) x (𝒟.proj (A.c n) (𝒟.pt x v)) = v := by
          rw [annulusChart_proj (a1 v hv hv').1 (pt_mem_disk hv1.le hv1), chart_pt hv1.le]
        have c3 := (𝒟.annulusChart (A.c n) x).map_source c1
        have c4 := (𝒟.annulusChart (A.c n) x).left_inv c1
        rw [c2] at c3 c4
        exact ⟨c3, c4⟩
    have hw1 : ‖w‖ < ρ₁ := hw.trans_lt hle1
    have hw2 : (A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ₁ < ‖w‖ := fun h0 =>
      (div_lt_div_of_pos_left (norm_pos_iff.2 h0) hρ hle1).trans_le (hw' h0)
    obtain ⟨c1, c2⟩ := hsrc w hw1 hw2
    refine (transition_differentiableAt (annulusChart_hol (A.hk n)) (annulusChart_hol (A.hk' n)) (A.φ n) c1
      (by rw [c2]; exact (b1 w hw hw').2)).congr_of_eventuallyEq ?_
    have c3 : ∀ᶠ v : ℂ in 𝓝 w, ‖v‖ < ρ₁ ∧ ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ₁ < ‖v‖) := by
      refine (continuous_norm.continuousAt.eventually (gt_mem_nhds hw1)).and ?_
      by_cases h0 : (A.c n).at' x = 0
      · exact Eventually.of_forall fun v h => absurd h0 h
      · exact (continuous_norm.continuousAt.eventually (lt_mem_nhds (hw2 h0))).mono fun v hv _ => hv
    filter_upwards [c3] with v hv
    rw [neckF, ← (hsrc v hv.1 hv.2).2]
  intro w hw hw'
  refine ⟨(b1 w hw hw').1, (b1 w hw hw').2, ?_⟩
  by_cases h0 : (A.c n).at' x = 0
  · -- a node which is not glued
    have hF0 : A.neckF n x 0 = 0 := by
      have c1 := (b1 0 (by simpa using hρ.le) fun h => absurd h0 h).2
      rw [pt_zero] at c1
      have c2 : (A.φ n).φ (𝒟.proj (A.c n) x.1) ∈ nodalPts (𝒟.glueC (A.c' n) (A.k' n) (A.hk' n)) := by
        have := (nodalMap (A.φ n) ⟨_, (mem_nodalPts_glueC (A.hk n)).2 ⟨x, h0, rfl⟩⟩).2
        rwa [nodalMap_coe] at this
      obtain ⟨y', hy', hy2⟩ := (mem_nodalPts_glueC (A.hk' n)).1 c2
      obtain ⟨p, hp1, hp2, hp3⟩ := mem_annulusChart_iff.1 c1
      have c4 : y'.1 = p := (proj_nodal_eq_iff hy' hp1).1 (hy2.trans hp3.symm)
      rw [← c4] at hp2
      have c5 : y' = x := eq_of_nodal_mem (disk_subset_cdisk _ _ hp2)
      rw [neckF, pt_zero, ← hy2, c5, annulusChart_proj ((nodal_mem_dom_iff x).2 (a8.1 h0)) (self_mem_disk x one_pos),
        𝒟.zero]
    refine (norm_sub_le_of_disc (δ := δ n) hρ (fun v hv => b2 v hv fun h => absurd h0 h) hF0 (fun v hv => ?_) hw).trans ?_
    · rw [hcirc1 x v hv (a5 v hv)]; exact a3 v hv
    · nlinarith [norm_nonneg w, mul_nonneg d0 (norm_nonneg w)]
  · have hcρ : ‖(A.c n).at' x‖ / ρ ≤ ρ := (div_le_iff₀ hρ).2 a7.le
    refine norm_sub_le_of_neck (F' := A.neckF n (partner x)) (c' := (A.c' n).at' x) h0 hρ hcρ d0 d1
      (fun v hv hv' => b2 v hv' fun _ => hv) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (hw' h0) hw
    · have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact hρ)
      have hv1 : ‖v‖ < 1 := by rw [hv]; exact hρ1
      have hcv : ‖(A.c n).at' x / v‖ = ‖(A.c n).at' x‖ / ρ := by rw [norm_div, hv]
      have hcv1 : ‖(A.c n).at' x / v‖ < 1 := by rw [hcv]; exact hcρ.trans_lt hρ1
      have hrel : 𝒟.RelAt (A.c n) x (𝒟.pt x ((A.c n).at' x / v)) (𝒟.pt (partner x) v) :=
        ⟨h0, pt_mem_disk hcv1.le hcv1, pt_mem_disk hv1.le hv1, by
          rw [chart_pt hcv1.le, chart_pt hv1.le, div_mul_cancel₀ _ hv0]⟩
      rw [neckF, neckF, ← hrel.proj_eq]
      exact annulusChart_mul (fun h => h0 (a8.2 h)) (b1 _ (by rw [hcv]; exact hcρ) fun _ => hcv.ge).2
    · rw [hcirc1 x v hv (a5 v hv)]; exact a3 v hv
    · rw [hcirc1 (partner x) v hv (a6 v hv)]; exact a4 v hv

end NearId

end Neck

end IsoSeq

end GWMemoir.General

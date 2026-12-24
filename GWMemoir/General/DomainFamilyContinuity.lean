import GWMemoir.General.DomainFamilyVanishingClosed
import GWMemoir.General.DomainFamilyClosedNecks
import GWMemoir.General.DomainFamilyLocalUniversal
import GWMemoir.General.DomainFamilyCenter
import GWMemoir.General.DomainFamilyUniversal
import GWMemoir.General.DeligneMumfordTopology

/-!
# The continuity of the map `p`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Definition 2.12 and Theorem 2.13, pp. 20–24.

Let `(a, v) ↦ α_{(a, v)}` be the family over `O`.  The map `p(a, v) = [α_{(a, v)}]` into the space `N` is continuous for the
DM-topology.  Let `Y = α_{o₀}` be a member with `[Y]` in a set `V(β, U, D, ε)`, so `Y ≅ (S_{b₀}, k₀)`, `S` the surface of `β`.
There is an effective family `J(v)` of structures on `Y` which is constant on the images of the closed discs of `D`.
It lifts to structures on `S`, near `k₀` in the `C^∞`-topology and standard on the discs of `D`.  The members `α_o` for `o`
near `o₀` are glued from `Y`, with structures and parameters near `(j, 0)`, hence isomorphic to surfaces glued from
`(Y, J(v))` with the discs which come from `D`.  These are the surfaces `(S_b, k)` for `b` near `b₀`, where `k` is the lift
of `J(v)`; so `[α_o] ∈ V(β, U, D, ε)`.

## Main results

* `FrozenBase.K_liftStr`: the structure on `Y` which belongs to a lifted structure.
* `MarkedSurface.exists_iso_unfreeze`: thawing for marked surfaces.
* **`MarkedSurface.eventually_glue_iso`**: the surfaces glued from `(S_{b₀}, k₀)` are surfaces `(S_b, k)`.
* **`LocalFamily.continuous_cls`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase

/-! ### Structures on the frozen surface -/

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y} (T : TwistFamily B.𝒟 B.c₀)

/-- **The structure on `Y` which belongs to the lift of `J` is `J`**, if the parameter is `c₀` at the frozen pairs. -/
theorem K_liftStr {O : Set Y.S} (hO : B.NeckSet O) {J : AlmostComplexStructure E2 Y.S}
    (hJ : ∀ y ∈ O, J.J y = Y.j.J y) {t : GluePar B.𝒟} (ht : t.2.1 ∈ T.V) (h1 : t.1.1 = B.liftStr J)
    (h : ∀ x : nodalPts X, B.c₀.at' x ≠ 0 → t.2.at' x = B.c₀.at' x) : K T t = J := by
  refine acs_ext fun y => ?_
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  have h2 := (eventually_intertwines_sec T hp).self_of_nhds t ht
  have e : (fun y => T.Φ t.2.1 (B.sec hp y)) = B.sec hp :=
    funext fun y => (twist_congr T ht T.mem h _).trans (T.base _)
  rw [e, h1] at h2
  have h3 : Intertwines (B.liftStr J) J B.q (B.sec hp (B.q p)) := by
    rw [sec_q]; exact intertwines_q_liftStr hO hJ hp
  exact ((h3.comp h2).congr ((eventually_q_sec hp).mono fun _ h => h.symm)).unique intertwines_id immersive_id

end FrozenBase

namespace MarkedSurface

variable {L : Type} {β Y : MarkedSurface L} {D : SmallDiskStructure β.X} {c₀ : PlumbingPar β.X}
  {k₀ : AlmostComplexStructure E2 β.X.S} {hk₀ : D.AgreesOn k₀}

/-- The marked points of `Y` lie outside of the discs at the nodal points of `Y`. -/
lemma disjoint_discs_marks (hoff : Disjoint D.union β.marks) (h₀ : IsShort twoScale c₀)
    (ψ : MarkedSurface.Iso (β.glue D c₀ k₀ hk₀) Y) :
    Disjoint (ofIso twoScale h₀ hk₀ ψ.1).discs.union Y.marks := by
  refine disjoint_left.2 fun z hz hm => ?_
  obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 hz
  obtain ⟨l, hl⟩ := mem_iUnion.1 hm
  rw [← ψ.2 l] at hl
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hl
  have hpD : ∀ x, p ∉ D.cdisk x 1 := fun x hx =>
    disjoint_left.1 hoff (SmallDiskStructure.mem_union.2 ⟨x, hx⟩) (mem_iUnion_of_mem l hp)
  have hin : p ∈ (inner D twoScale).dom (innerPar twoScale c₀) := fun x _ h =>
    hpD x (disk_subset_cdisk _ _ (inner_cdisk_subset x (cdisk_mono ((innerPar twoScale c₀).norm_lt x).le h)))
  have e : ψ.1.φ (D.proj c₀ p) = (ofIso twoScale h₀ hk₀ ψ.1).q p := (ofIso_q h₀ hk₀ ψ.1 hin).symm
  rw [e] at hy
  exact hpD _ (disk_subset_cdisk _ _ (inner_cdisk_subset _ ((q_mem_discs_cdisk le_rfl hin).1 hy)))

/-- **Thawing for marked surfaces**: the surfaces glued from `Y` are the surfaces `(S_c, k)`. -/
theorem exists_iso_unfreeze (hoff : Disjoint D.union β.marks) (h₀ : IsShort twoScale c₀)
    (ψ : MarkedSurface.Iso (β.glue D c₀ k₀ hk₀) Y)
    (T : TwistFamily (ofIso twoScale h₀ hk₀ ψ.1).𝒟 (ofIso twoScale h₀ hk₀ ψ.1).c₀) {c : PlumbingPar β.X}
    (hs : IsShort twoScale c) (hc : (innerPar twoScale c).1 ∈ T.V) {k : AlmostComplexStructure E2 β.X.S}
    (hk : D.AgreesOn k) :
    Nonempty (MarkedSurface.Iso (Y.glue (ofIso twoScale h₀ hk₀ ψ.1).discs
      ((ofIso twoScale h₀ hk₀ ψ.1).par (innerPar twoScale c)) (K T (⟨k, inner_agreesOn hk⟩, innerPar twoScale c))
      (K_agreesOn T hc)) (β.glue D c k hk)) := by
  obtain ⟨φ, hφ⟩ := FrozenBase.exists_iso_unfreeze T hs hc hk
  have key : ∀ p ∈ β.marks, φ.φ ((ofIso twoScale h₀ hk₀ ψ.1).discs.proj _ (ψ.1.φ (D.proj c₀ p))) = D.proj c p :=
    fun p hp => (hφ _).trans (unfreeze_proj T hs hc fun x hx =>
      disjoint_left.1 hoff (SmallDiskStructure.mem_union.2 ⟨x, hx⟩) hp)
  refine ⟨⟨φ, fun l => ?_⟩⟩
  have hY : Y.P l = ψ.1.φ '' (D.proj c₀ '' β.P l) := (ψ.2 l).symm
  change φ.φ '' ((ofIso twoScale h₀ hk₀ ψ.1).discs.proj _ '' Y.P l) = D.proj c '' β.P l
  rw [hY]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨p, hp, (key p (mem_iUnion_of_mem l hp)).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, key p (mem_iUnion_of_mem l hp)⟩

/-- **The surfaces glued from a surface `Y ≅ (S_{b₀}, k₀)`** with small parameters, and with structures near the one of `Y`,
are surfaces `(S_b, k)` with `|b| < ε` and `k ∈ U`, if `|b₀| < ε` and `k₀ ∈ U`. -/
theorem eventually_glue_iso (hY : Y.Admissible) (hst : Y.IsStable) (hoff : Disjoint D.union β.marks)
    {U : Set (AlmostComplexStructure E2 β.X.S)} (hU : IsOpen U) (hkU : k₀ ∈ U) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    {b₀ : GluingPar β.X} (hb₀ : ∀ e, ‖b₀.1 e‖ < ε)
    (ψ : MarkedSurface.Iso (β.glue D (GluingProfile.exponential.par b₀) k₀ hk₀) Y) (𝒟' : SmallDiskStructure Y.X)
    (hoff' : Disjoint 𝒟'.union Y.marks) :
    ∀ᶠ t : GluePar 𝒟' in 𝓝 (⟨Y.X.j, fun _ _ _ => rfl⟩, 0), ∃ (a : GluingPar β.X) (k : AlmostComplexStructure E2 β.X.S)
      (hk : D.AgreesOn k), (∀ e, ‖a.1 e‖ < ε) ∧ k ∈ U ∧
        Nonempty (MarkedSurface.Iso (Y.glue 𝒟' t.2 t.1.1 t.1.2)
          (β.glue D (GluingProfile.exponential.par a) k hk)) := by
  classical
  have h₀ : IsShort twoScale (GluingProfile.exponential.par b₀) := isShort_exponential b₀
  set c₀ := GluingProfile.exponential.par b₀ with hc₀
  set B := ofIso twoScale h₀ hk₀ ψ.1 with hB
  obtain ⟨T⟩ := exists_twistFamily B.𝒟 B.c₀
  have hl : (twoScale.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 twoScale.ne_zero
  have hZ : Y.Z.Finite := hY.finite.union (finite_nodalPts _)
  have hker := ((prop_2_5 L) Y hY hst).1
  have : Nonempty Y.X.S := ⟨ψ.1.φ (glued_nonempty D c₀).some⟩
  -- the family on `Y`
  obtain ⟨ι, hι, φ, C, C₀, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := exists_closed_neck_charts D hk₀ ψ.1
  obtain ⟨d, J, hJ, hJ0, hrep, hJC⟩ := exists_effectiveFamily_closed Y.X hZ hker (φ := φ) (C := C) (C₀ := C₀)
    (fun i => ⟨p1 i, p2 i, p3 i, p4 i, p5 i, p6 i, p7 i⟩) p8
  have hJD : ∀ v x, ∀ p ∈ D.dom c₀, p ∈ D.cdisk x 1 →
      (J v).J (ψ.1.φ (D.proj c₀ p)) = Y.X.j.J (ψ.1.φ (D.proj c₀ p)) := fun v x p hp hx => by
    obtain ⟨i, hi⟩ := p9 x p hp hx
    exact hJC v i _ hi
  -- the neighbourhood of the frozen necks
  set O : Set Y.X.S := ⋃ e : Frozen c₀, neckOpen ψ.1 e.pt with hOdef
  have hO : B.NeckSet O := neckSet_iUnion ψ.1 h₀
  have hJO : ∀ v, ∀ y ∈ O, (J v).J y = Y.X.j.J y := fun v y hy => by
    obtain ⟨e, he⟩ := mem_iUnion.1 hy
    obtain ⟨p, h1, h2, rfl⟩ := exists_of_mem_neckChart ψ.1 e.pt he.1
    exact hJD v e.pt p h1 (disk_subset_cdisk _ _ h2)
  have hJB : ∀ v, B.discs.AgreesOn (J v) := fun v y z hz => by
    obtain ⟨p, hp, rfl⟩ := (mem_discs_cdisk le_rfl).1 hz
    have h1 : p ∈ (inner D twoScale).dom (innerPar twoScale c₀) :=
      (free_of_mem_cdisk (B := B) (B.up_eq_zero y) hp).mem_dom
    have e : B.q p = ψ.1.φ (D.proj c₀ p) := ofIso_q h₀ hk₀ ψ.1 h1
    rw [e]
    exact hJD v (B.up y) p (inner_dom_subset h₀ h1) (disk_subset_cdisk _ _ (inner_cdisk_subset _ hp))
  -- the lifted structures
  let κ : (Fin d → ℝ) → AlmostComplexStructure E2 β.X.S := fun v => B.liftStr (J v)
  have hκD : ∀ v, D.AgreesOn (κ v) := fun v x p hp => by
    refine (liftStr_eq hO (hJO v) fun hf => ?_).trans (hk₀ x p hp)
    have h1 : p ∈ (inner D twoScale).dom (innerPar twoScale c₀) := hf.mem_dom
    have e : B.q p = ψ.1.φ (D.proj c₀ p) := ofIso_q h₀ hk₀ ψ.1 h1
    rw [e]
    exact hJD v x p (inner_dom_subset h₀ h1) hp
  have hκ0 : κ 0 = k₀ := by
    change B.liftStr (J 0) = k₀
    rw [hJ0]; exact liftStr_base hO
  have hκc : ContinuousAt κ 0 := (smoothJ_liftStr hO hJ.self_of_nhds hJO).continuousAt
  -- the germ
  obtain ⟨ν, lam, c', f, hν0, -, hgerm⟩ := exists_isomorphisms_glued (𝒟 := 𝒟') (𝒟₁ := B.discs) hZ
    subset_union_right (fun i => i.elim0) hJ0 hJ hrep (Eventually.of_forall hJB)
    (t₀ := ((⟨Y.X.j, fun _ _ _ => rfl⟩, 0) : GluePar 𝒟')) rfl rfl
  set t₀ : GluePar 𝒟' := (⟨Y.X.j, fun _ _ _ => rfl⟩, 0) with ht₀
  have hg0 := hgerm.self_of_nhds
  -- the parameters
  let G : (Y.X.nodes → ℂ) → β.X.nodes → ℂ := fun u => B.c₀.1 + extend B.upEdge u 0
  have hG : Continuous G := continuous_const.add (LocalFamily.contDiff_extend B.upEdge).continuous
  have hG0 : G 0 = B.c₀.1 := by
    have h : extend B.upEdge (0 : Y.X.nodes → ℂ) (0 : β.X.nodes → ℂ) = 0 := by
      funext e
      rw [extend_def]; split_ifs <;> rfl
    change B.c₀.1 + extend B.upEdge 0 0 = _
    rw [h, add_zero]
  have hGu : ∀ u e, G u (B.upEdge e) = u e := fun u e => by
    change B.c₀.1 _ + extend B.upEdge u 0 _ = _
    rw [c₀_upEdge, upEdge_injective.extend_apply, zero_add]
  have hGf : ∀ u (x : nodalPts β.X), B.c₀.at' x ≠ 0 → G u (nodeOf x) = B.c₀.at' x := fun u x hx => by
    change B.c₀.1 _ + extend B.upEdge u (0 : β.X.nodes → ℂ) _ = _
    rw [extend_apply', Pi.zero_apply, add_zero]; · rfl
    rintro ⟨e, he⟩
    exact hx ((congrArg B.c₀.1 he).symm.trans (c₀_upEdge e))
  have hcc : Tendsto (fun t => (c' t).1) (𝓝 t₀) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun e => ?_
    have h1 : ContinuousAt (fun t : GluePar 𝒟' => t.2.1 e * lam t e) t₀ :=
      ((continuous_apply e).comp (continuous_subtype_val.comp continuous_snd)).continuousAt.mul
        (continuousAt_pi.1 hg0.continuousAt_lam e)
    have h2 : t₀.2.1 e * lam t₀ e = 0 := zero_mul _
    have h3 := h1.tendsto
    rw [h2] at h3
    exact h3.congr' (hgerm.mono fun t ht => (ht.par e).symm)
  have hGc : Tendsto (fun t => G (c' t).1) (𝓝 t₀) (𝓝 B.c₀.1) := by
    have h1 := (hG.tendsto 0).comp hcc
    rwa [hG0] at h1
  have hsmall : ∀ᶠ t in 𝓝 t₀, ∀ e, ‖G (c' t).1 e / (twoScale.1 : ℂ) ^ 2‖ < ‖gluingConst ε‖ := by
    refine eventually_all.2 fun e => ?_
    have h1 : Tendsto (fun t => ‖G (c' t).1 e / (twoScale.1 : ℂ) ^ 2‖) (𝓝 t₀)
        (𝓝 ‖B.c₀.1 e / (twoScale.1 : ℂ) ^ 2‖) := ((tendsto_pi_nhds.1 hGc e).div_const _).norm
    refine h1.eventually (isOpen_Iio.mem_nhds ?_)
    have h2 : B.c₀.1 e / (twoScale.1 : ℂ) ^ 2 = gluingConst (b₀.1 e) := by
      have h3 : B.c₀.1 e = (twoScale.1 : ℂ) ^ 2 * c₀.1 e := innerPar_val h₀ e
      rw [h3, mul_div_cancel_left₀ _ hl]; exact GluingProfile.exponential.par_val b₀ e
    rw [mem_Iio, h2]
    refine (norm_gluingConst_lt_iff (by exact_mod_cast hε.ne')).2 ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]; exact hb₀ e
  have hνU : ∀ᶠ t in 𝓝 t₀, κ (ν t) ∈ U := by
    have h1 : ContinuousAt (fun t => κ (ν t)) t₀ :=
      ContinuousAt.comp (g := κ) (by rw [hν0]; exact hκc) hg0.continuousAt
    exact h1.eventually (hU.mem_nhds (by beta_reduce; rw [hν0, hκ0]; exact hkU))
  filter_upwards [hgerm, hsmall, hνU, hGc.eventually (T.isOpen.mem_nhds T.mem)] with t ht h1 h2 h3
  choose a ha ha' using fun e => exists_gluingConst_eq hε (h1 e)
  let b : GluingPar β.X := ⟨a, fun e => (ha' e).trans hε'⟩
  have hbs : IsShort twoScale (GluingProfile.exponential.par b) := isShort_exponential b
  have hbG : (innerPar twoScale (GluingProfile.exponential.par b)).1 = G (c' t).1 := funext fun e => by
    rw [innerPar_val hbs, GluingProfile.par_val]
    change _ * gluingConst (a e) = _
    rw [ha, mul_div_cancel₀ _ hl]
  have hbV : (innerPar twoScale (GluingProfile.exponential.par b)).1 ∈ T.V := by rw [hbG]; exact h3
  have hbc : c' t = B.par (innerPar twoScale (GluingProfile.exponential.par b)) :=
    Subtype.ext (funext fun e => ((congrFun hbG (B.upEdge e)).trans (hGu _ e)).symm)
  have hKJ : J (ν t) = K T (⟨κ (ν t), inner_agreesOn (hκD _)⟩, innerPar twoScale (GluingProfile.exponential.par b)) :=
    (K_liftStr T hO (hJO _) (t := (⟨κ (ν t), inner_agreesOn (hκD _)⟩,
      innerPar twoScale (GluingProfile.exponential.par b))) hbV rfl fun x hx => (congrFun hbG (nodeOf x)).trans (hGf _ x hx)).symm
  refine ⟨b, κ (ν t), hκD _, ha', h2, ?_⟩
  obtain ⟨h4, φ₁, e1⟩ := ht.iso
  obtain ⟨φ₂, e2⟩ := exists_iso_relabel hbc hKJ h4 (K_agreesOn T hbV)
  obtain ⟨φ₃⟩ := MarkedSurface.exists_iso_unfreeze hoff h₀ ψ T hbs hbV (hκD (ν t))
  have φ₁₂ : MarkedSurface.Iso (Y.glue 𝒟' t.2 t.1.1 t.1.2) (Y.glue B.discs
      (B.par (innerPar twoScale (GluingProfile.exponential.par b)))
      (K T (⟨κ (ν t), inner_agreesOn (hκD _)⟩, innerPar twoScale (GluingProfile.exponential.par b))) (K_agreesOn T hbV)) := by
    refine ⟨φ₁.trans φ₂, fun l => ?_⟩
    change (φ₁.trans φ₂).φ '' (𝒟'.proj _ '' Y.P l) = B.discs.proj _ '' Y.P l
    refine (image_image _ _ _).trans (image_congr fun p hp => ?_)
    have h5 : p ∈ Y.marks := mem_iUnion_of_mem l hp
    refine (e2 _).trans ((congrArg (relabel B.discs _ _) ((e1 _).trans (ht.fix p (Or.inl h5) fun x h =>
      disjoint_left.1 hoff' (SmallDiskStructure.mem_union.2 ⟨x, h⟩) h5))).trans (relabel_proj hbc p))
  exact ⟨φ₁₂.trans φ₃⟩

end MarkedSurface

/-! ### The map `p` -/

namespace LocalFamily

variable {L : Type} {α : MarkedSurface L} {κ : GluingProfile}

/-- **The map `p(a, v) = [α_{(a, v)}]` is continuous** in the DM-topology. -/
theorem continuous_cls (F : LocalFamily α) (hα : α.Admissible) (hst : ∀ o, (F.surf κ o).IsStable) (hs : F.Short κ) :
    Continuous (F.cls κ hα hst) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨β, D, U, ε, h, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun o₀ ho₀ => ?_
  obtain ⟨b₀, k₀, hk₀, h1, h2, hb₀, hkU, he⟩ := ho₀
  obtain ⟨ψ⟩ := Moduli.mk_eq_iff.1 he
  set B := frozenBase hs o₀ with hB
  set T := frozenTwist hs o₀ with hT
  let ψ₀ : MarkedSurface.Iso (α.glue F.𝒟 (F.c κ o₀) (F.𝔡.j o₀.1.2) (F.agreesOn o₀)) (F.surf κ o₀) :=
    MarkedSurface.Iso.refl _
  have hoff' : Disjoint B.discs.union (F.surf κ o₀).marks :=
    MarkedSurface.disjoint_discs_marks F.off_marks (hs o₀) ψ₀
  have key := MarkedSurface.eventually_glue_iso (F.admissible hα κ o₀) (hst o₀) h.off_marks h.isOpen hkU h.pos h.lt hb₀
    ψ.symm B.discs hoff'
  -- the surfaces of the family are glued from `Y`
  have hag : ∀ t : GluePar B.𝒟, B.discs.AgreesOn (K T t) := fun t => by
    by_cases ht : t.2.1 ∈ T.V
    · exact K_agreesOn T ht
    · rw [K, dif_neg ht]; exact fun _ _ _ => rfl
  let τ : F.O → GluePar B.discs := fun o => (⟨K T (F.gpar κ o), hag _⟩, B.par (F.gpar κ o).2)
  have hτ0 : τ o₀ = (⟨(F.surf κ o₀).X.j, fun _ _ _ => rfl⟩, 0) :=
    Prod.ext (Subtype.ext (K_base T)) (Subtype.ext (funext fun e => c₀_upEdge (B := B) e))
  have hτc : ContinuousAt τ o₀ := by
    refine ContinuousAt.prodMk ?_ ?_
    · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
      exact ContinuousAt.comp (g := K T) (continuousAt_K T T.mem) (continuous_gpar hs).continuousAt
    · exact ContinuousAt.comp (g := B.par) ((B.smoothPar_par _).continuousAt continuous_subtype_val.continuousAt)
        (continuous_gpar_snd hs).continuousAt
  have hτ : ∀ᶠ o in 𝓝 o₀, _ := hτc.eventually (by rw [hτ0]; exact key)
  filter_upwards [hτ, eventually_gpar_mem hs o₀] with o ⟨a, k, hk, a1, a2, ⟨φ⟩⟩ ho
  obtain ⟨φ₀⟩ := MarkedSurface.exists_iso_unfreeze F.off_marks (hs o₀) ψ₀ T (hs o) ho (F.agreesOn o)
  have φ' : MarkedSurface.Iso (F.surf κ o) (β.glue D (GluingProfile.exponential.par a) k hk) := φ₀.symm.trans φ
  obtain ⟨b1, b2⟩ : (β.glue D (GluingProfile.exponential.par a) k hk).Admissible ∧
      (β.glue D (GluingProfile.exponential.par a) k hk).IsStable :=
    ⟨h.adm.glue (MarkedSurface.marks_subset_dom h.off_marks) (MarkedSurface.injOn_marks h.off_marks), (hst o).of_iso φ'⟩
  exact ⟨a, k, hk, b1, b2, a1, a2, Moduli.mk_eq_iff.2 ⟨φ'⟩⟩

end LocalFamily

end GWMemoir.General

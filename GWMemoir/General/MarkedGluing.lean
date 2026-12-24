import GWMemoir.General.GluedFamily
import GWMemoir.General.CInftyTopology

/-!
# The glued family `(a, v) ↦ α_{(a, v)}` of a good deformation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 13–18 and 23–24.

## Main definitions

* `MarkedSurface.glue α 𝒟 c k`: the surface `(S_c, k_c, M_c, D_c)` with its labelled marked points;
  `MarkedSurface.Admissible.glue`: it satisfies the conditions on marked points.
* `MarkedSurface.glueIsoOf`: the canonical isomorphism `g_c` for an isomorphism `g : α → β`.
* `GluingProfile`: the exponential and the logarithmic gluing profile; `GluingProfile.par κ a`: the
  plumbing parameter `e^{-2π(φ(|a|) + iϑ)}`, which is `a` itself for the logarithmic profile.
* `GluingData α`: a good deformation `j(v)` and a small disk structure, invariant under `G`, away
  from the marked points and with `j(v) = j` on the discs; `exists_gluingData`: it exists for every
  good deformation (Proposition 2.8).
* **`LocalFamily α`**: with an open invariant `O ⊂ N × E` containing `0`; `LocalFamily.surf κ o` is
  the surface `α_{(a, v)} = (S_a, j(a, v), M_a, D_a)`, `o = (a, v) ∈ O`.
* `LocalFamily.mulAction`: the action `g ∗ (a, v)`, `LocalFamily.canon`: the canonical isomorphisms
  `g_a : α_{(a, v)} → α_{g ∗ (a, v)}`; `LocalFamily.coreSmoothAt_canon`: they are core-smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {L : Type}

/-! ## 1. Gluing of marked surfaces -/

namespace MarkedSurface

/-- **The glued surface** `(S_c, k_c, M_c, D_c)`. -/
def glue (α : MarkedSurface L) (𝒟 : SmallDiskStructure α.X) (c : PlumbingPar α.X)
    (k : AlmostComplexStructure E2 α.X.S) (hk : 𝒟.AgreesOn k) : MarkedSurface L :=
  ⟨𝒟.glueC c k hk, fun l => 𝒟.proj c '' α.P l⟩

variable {α β : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {𝒟' : SmallDiskStructure β.X}
  {c : PlumbingPar α.X} {c' : PlumbingPar β.X} {k : AlmostComplexStructure E2 α.X.S}
  {k' : AlmostComplexStructure E2 β.X.S} {hk : 𝒟.AgreesOn k} {hk' : 𝒟'.AgreesOn k'}

lemma marks_glue : (α.glue 𝒟 c k hk).marks = 𝒟.proj c '' α.marks := image_iUnion.symm

/-- The marked points of `S_c`, if no marked point of `S` is cut off and no two are identified. -/
theorem Admissible.glue (h : α.Admissible) (hd : α.marks ⊆ 𝒟.dom c)
    (hi : InjOn (𝒟.proj c) α.marks) : (α.glue 𝒟 c k hk).Admissible where
  finite := by rw [marks_glue]; exact h.finite.image _
  disjoint l l' hl := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have := hi (mem_iUnion_of_mem _ hq) (mem_iUnion_of_mem _ hp) hpq
    exact disjoint_left.1 (h.disjoint l l' hl) hp (this ▸ hq)
  off_nodes := by
    rw [marks_glue]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hn
    obtain ⟨y, h0, hy⟩ := (SmallDiskStructure.mem_nodalPts_glueC hk).1 hn
    have := (SmallDiskStructure.proj_nodal_eq_iff h0 (hd hp)).1 hy
    exact disjoint_left.1 h.off_nodes hp (this ▸ y.2)

lemma marks_subset_dom (hoff : Disjoint 𝒟.union α.marks) : α.marks ⊆ 𝒟.dom c := fun _ hp =>
  SmallDiskStructure.mem_dom_of_not_mem fun x h => disjoint_left.1 hoff
    (SmallDiskStructure.mem_union.2 ⟨x, SmallDiskStructure.disk_subset_cdisk _ _ h⟩) hp

lemma injOn_marks (hoff : Disjoint 𝒟.union α.marks) : InjOn (𝒟.proj c) α.marks := by
  intro p hp q hq h
  rcases (SmallDiskStructure.proj_eq_iff (marks_subset_dom hoff hp)
    (marks_subset_dom hoff hq)).1 h with h | ⟨x, h⟩
  · exact h
  · exact absurd hp (disjoint_left.1 hoff (SmallDiskStructure.mem_union.2
      ⟨x, SmallDiskStructure.disk_subset_cdisk _ _ h.2.1⟩))

/-- **The canonical isomorphism** `g_c : α_{(c, k)} → β_{(c', k')}`, `c' = g ∗ c` (p. 18). -/
def glueIsoOf (g : Iso α β) (hg : MapsDisks g.1 𝒟 𝒟') (hc : Transports g.1 𝒟 𝒟' c c')
    (hgk : IsHolDiffeo g.φ k k') (hd : α.marks ⊆ 𝒟.dom c) :
    Iso (α.glue 𝒟 c k hk) (β.glue 𝒟' c' k' hk') :=
  ⟨glueCIso hk hk' hg hc hgk, fun l => by
    change (glueCIso hk hk' hg hc hgk).φ '' (𝒟.proj c '' α.P l) = 𝒟'.proj c' '' β.P l
    rw [← g.2 l, image_image, image_image]
    exact image_congr fun p hp => glueCIso_proj hg hc hgk (hd (mem_iUnion_of_mem l hp))⟩

lemma glueIsoOf_proj (g : Iso α β) (hg : MapsDisks g.1 𝒟 𝒟') (hc : Transports g.1 𝒟 𝒟' c c')
    (hgk : IsHolDiffeo g.φ k k') (hd : α.marks ⊆ 𝒟.dom c) {p : α.X.S} (hp : p ∈ 𝒟.dom c) :
    (glueIsoOf (hk := hk) (hk' := hk') g hg hc hgk hd).φ (𝒟.proj c p) = 𝒟'.proj c' (g.φ p) :=
  glueCIso_proj hg hc hgk hp

/-- At `c = 0` the glued surface is `(S, k, M, D)`. -/
def glueZero (α : MarkedSurface L) (𝒟 : SmallDiskStructure α.X)
    (k : AlmostComplexStructure E2 α.X.S) (hk : 𝒟.AgreesOn k) :
    Iso (α.withJ k) (α.glue 𝒟 0 k hk) := ⟨SmallDiskStructure.glueZeroIso hk, fun _ => rfl⟩

end MarkedSurface

/-! ## 2. The gluing profiles -/

/-- The two gluing profiles of the memoir (p. 17): `φ(r) = e^{1/r} - e` and
`φ(r) = -(1/2π) ln r`. -/
inductive GluingProfile
  | exponential
  | logarithmic

namespace GluingProfile

/-- The number `e^{-2π(φ(|a|) + iϑ)}`. -/
def const : GluingProfile → ℂ → ℂ
  | exponential => gluingConst
  | logarithmic => id

/-- For the logarithmic profile it is `a`: the general formula. -/
lemma const_logarithmic (a : ℂ) : logarithmic.const a =
    gluingConstOf (fun r => -(1 / (2 * Real.pi)) * Real.log r) a := (gluingConstOf_log a).symm

lemma contDiff_const (κ : GluingProfile) : ContDiff ℝ ∞ κ.const := by
  cases κ
  · exact contDiff_gluingConst
  · exact contDiff_id

variable {m : ℕ} {X Y : NodalSurface m}

/-- The plumbing parameter of a gluing parameter. -/
def par : GluingProfile → GluingPar X → PlumbingPar X
  | exponential => GluingPar.toPlumbing
  | logarithmic => fun a => ⟨a.1, fun p => (a.2 p).trans (by norm_num)⟩

lemma par_val (κ : GluingProfile) (a : GluingPar X) (p : X.nodes) :
    (κ.par a).1 p = κ.const (a.1 p) := by cases κ <;> rfl

@[simp] lemma par_zero (κ : GluingProfile) : κ.par (0 : GluingPar X) = 0 := by
  cases κ
  · exact GluingPar.toPlumbing_zero
  · rfl

lemma continuous_par (κ : GluingProfile) : Continuous (κ.par (X := X)) := by
  cases κ
  · exact GluingPar.continuous_toPlumbing
  · exact continuous_subtype_val.subtype_mk _

lemma par_injective (κ : GluingProfile) : Injective (κ.par (X := X)) := by
  cases κ
  · exact GluingPar.toPlumbing_injective
  · intro a b h
    have h' := congrArg (fun c : PlumbingPar X => c.1) h
    exact Subtype.ext h'

/-- `c(g ∗ a) = g ∗ c(a)`. -/
lemma par_map (κ : GluingProfile) {g : X.Iso Y} {𝒟 : SmallDiskStructure X}
    {𝒟' : SmallDiskStructure Y} (hg : MapsDisks g 𝒟 𝒟') (a : GluingPar X) :
    κ.par (a.map hg) = (κ.par a).map hg := by
  cases κ
  · exact GluingPar.map_toPlumbing hg a
  · rfl

end GluingProfile

/-- For a smooth family `a(t)` the plumbing parameters are smooth, for both profiles. -/
lemma SmoothGluingPar.par {m : ℕ} {X : NodalSurface m} {T : Type*} [TopologicalSpace T] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W} {a : T → GluingPar X} {t₀ : T}
    (h : SmoothGluingPar θ a t₀) (κ : GluingProfile) : SmoothPar θ (fun t => κ.par (a t)) t₀ := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨fun w p => κ.const (A w p), contDiffAt_pi.2 fun p =>
    κ.contDiff_const.contDiffAt.comp _ (contDiffAt_pi.1 hA p), ?_⟩
  filter_upwards [he] with t ht
  funext p
  rw [← ht, GluingProfile.par_val]

/-! ## 3. The family `α_{(a, v)}` -/

/-- **A good deformation together with a small disk structure on which it is constant** (p. 17). -/
structure GluingData (α : MarkedSurface L) where
  𝔡 : GoodDeformation α
  𝒟 : SmallDiskStructure α.X
  /-- the union of the discs is invariant under `G` -/
  mapsDisks : ∀ g : α.Aut, MapsDisks g.1 𝒟 𝒟
  /-- the discs do not meet `M` -/
  off_marks : Disjoint 𝒟.union α.marks
  /-- `j(v) = j` on the discs -/
  agrees : ∀ v ∈ 𝔡.V, 𝒟.AgreesOn (𝔡.j v)

/-- **Proposition 2.8**: for every good deformation of a stable surface, and every neighbourhood of
the nodal points, there is a small disk structure as in `GluingData` in the neighbourhood. -/
theorem exists_gluingData {α : MarkedSurface L} (hα : α.Admissible) (hst : α.IsStable)
    (𝔡 : GoodDeformation α) {N : Set α.X.S} (hN : IsOpen N) (hDN : nodalPts α.X ⊆ N) :
    ∃ G : GluingData α, G.𝔡 = 𝔡 ∧ G.𝒟.union ⊆ N := by
  obtain ⟨U, hU, hZ, hj⟩ := 𝔡.constant
  have hfin : (α.Aut : Set (α.X.Iso α.X)).Finite := @toFinite _ _ hst
  have hO : IsOpen (N ∩ U ∩ α.marksᶜ) := (hN.inter hU).inter hα.finite.isClosed.isOpen_compl
  have hm : ∀ x : nodalPts α.X, N ∩ U ∩ α.marksᶜ ∈ 𝓝 x.1 := fun x =>
    hO.mem_nhds ⟨⟨hDN x.2, hZ (Or.inr x.2)⟩, fun h => disjoint_left.1 hα.off_nodes h x.2⟩
  obtain ⟨𝒟, h1, h2⟩ := exists_smallDiskStructure_invariant α.X α.Aut hfin α.Aut.one_mem
    (fun g hg h hh => α.Aut.mul_mem hh hg) (fun g hg => α.Aut.inv_mem hg) hm
  have h3 := SmallDiskStructure.union_subset h1
  exact ⟨⟨𝔡, 𝒟, fun g => h2 g.1 g.2, disjoint_left.2 fun p hp => (h3 hp).2,
    fun v hv x p hp => hj v hv p (h3 (SmallDiskStructure.mem_union.2 ⟨x, hp⟩)).1.2⟩, rfl,
    fun p hp => (h3 hp).1.1⟩

namespace GluingData

variable {α : MarkedSurface L} (G : GluingData α)

/-- The vector space `N × E` of the parameters `(a, v)`. -/
abbrev Param : Type := (α.X.nodes → ℂ) × G.𝔡.E

/-- The linear action `g ∗ (a, v) = (σ_N(g) a, g ∗ v)` on `N × E` (p. 17). -/
def act (g : α.Aut) (o : G.Param) : G.Param := (mapN g.1 G.𝒟 G.𝒟 o.1, G.𝔡.ρ g o.2)

lemma act_one (o : G.Param) : G.act 1 o = o :=
  Prod.ext (mapN_refl (𝒟 := G.𝒟) o.1) (by simp [act])

lemma act_mul (f g : α.Aut) (o : G.Param) : G.act (f * g) o = G.act f (G.act g o) :=
  Prod.ext (mapN_trans (G.mapsDisks g) (G.mapsDisks f) o.1) (by simp [act])

lemma act_zero (g : α.Aut) : G.act g 0 = 0 :=
  Prod.ext (map_zero (mapN g.1 G.𝒟 G.𝒟)) (map_zero (G.𝔡.ρ g))

/-- The action is linear and smooth. -/
lemma contDiff_act (g : α.Aut) : ContDiff ℝ ∞ (G.act g) := by
  have h1 : ContDiff ℝ ∞ fun a : α.X.nodes → ℂ => mapN g.1 G.𝒟 G.𝒟 a :=
    contDiff_pi.2 fun e => contDiff_const.mul (contDiff_apply ℝ ℂ _)
  exact (h1.comp contDiff_fst).prodMk
    (((G.𝔡.ρ g).restrictScalars ℝ).contDiff.comp contDiff_snd)

lemma continuous_act (g : α.Aut) : Continuous (G.act g) := (G.contDiff_act g).continuous

/-- The largest set of parameters: `|a| < 1/2`, `v ∈ V`. -/
def maxO : Set G.Param := {o | (∀ p, ‖o.1 p‖ < 1 / 2) ∧ o.2 ∈ G.𝔡.V}

lemma isOpen_maxO : IsOpen G.maxO := by
  have h1 : IsOpen {o : G.Param | ∀ p, ‖o.1 p‖ < 1 / 2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_lt
      (((continuous_apply p).comp continuous_fst).norm) continuous_const
  exact h1.inter (G.𝔡.isOpen_V.preimage continuous_snd)

lemma zero_mem_maxO : (0 : G.Param) ∈ G.maxO := ⟨fun p => by simp, G.𝔡.zero_mem⟩

lemma act_mem_maxO (g : α.Aut) {o : G.Param} (ho : o ∈ G.maxO) : G.act g o ∈ G.maxO :=
  ⟨(G.mapsDisks g).norm_mapN_lt ho.1, G.𝔡.invariant g _ ho.2⟩

end GluingData

/-- **The family `(a, v) ↦ α_{(a, v)}` over an open invariant neighbourhood `O` of `0`.** -/
structure LocalFamily (α : MarkedSurface L) extends GluingData α where
  O : Set toGluingData.Param
  isOpen_O : IsOpen O
  zero_mem : (0 : toGluingData.Param) ∈ O
  subset : O ⊆ toGluingData.maxO
  invariant : ∀ g, ∀ o ∈ O, toGluingData.act g o ∈ O

/-- The family over the largest set of parameters. -/
def GluingData.family {α : MarkedSurface L} (G : GluingData α) : LocalFamily α where
  toGluingData := G
  O := G.maxO
  isOpen_O := G.isOpen_maxO
  zero_mem := G.zero_mem_maxO
  subset := subset_rfl
  invariant g _ ho := G.act_mem_maxO g ho

namespace LocalFamily

variable {α : MarkedSurface L} (F : LocalFamily α)

/-- The gluing parameter of `o = (a, v)`. -/
def a (o : F.O) : GluingPar α.X := ⟨o.1.1, (F.subset o.2).1⟩

lemma v_mem (o : F.O) : o.1.2 ∈ F.𝔡.V := (F.subset o.2).2

/-- The plumbing parameter of `o = (a, v)`. -/
def c (κ : GluingProfile) (o : F.O) : PlumbingPar α.X := κ.par (F.a o)

lemma agreesOn (o : F.O) : F.𝒟.AgreesOn (F.𝔡.j o.1.2) := F.agrees _ (F.v_mem o)

/-- **The surface `α_{(a, v)} = (S_a, j(a, v), M_a, D_a)`**, `o = (a, v)`. -/
def surf (κ : GluingProfile) (o : F.O) : MarkedSurface L :=
  α.glue F.𝒟 (F.c κ o) (F.𝔡.j o.1.2) (F.agreesOn o)

lemma marks_dom (κ : GluingProfile) (o : F.O) : α.marks ⊆ F.𝒟.dom (F.c κ o) :=
  MarkedSurface.marks_subset_dom F.off_marks

lemma admissible (hα : α.Admissible) (κ : GluingProfile) (o : F.O) : (F.surf κ o).Admissible :=
  hα.glue (F.marks_dom κ o) (MarkedSurface.injOn_marks F.off_marks)

/-- The parameter `(0, 0)`. -/
instance : Zero F.O := ⟨⟨0, F.zero_mem⟩⟩

/-- **The action `g ∗ (a, v)`** of `G` on `O`. -/
instance mulAction : MulAction α.Aut F.O where
  smul g o := ⟨F.act g o.1, F.invariant g _ o.2⟩
  one_smul o := Subtype.ext (F.act_one o.1)
  mul_smul f g o := Subtype.ext (F.act_mul f g o.1)

lemma smul_val (g : α.Aut) (o : F.O) : (g • o).1 = F.act g o.1 := rfl

lemma smul_zero' (g : α.Aut) : g • (0 : F.O) = 0 := Subtype.ext (F.act_zero g)

lemma continuous_smul (g : α.Aut) : Continuous fun o : F.O => g • o :=
  ((F.continuous_act g).comp continuous_subtype_val).subtype_mk _

lemma transports (κ : GluingProfile) (g : α.Aut) (o : F.O) :
    Transports g.1 F.𝒟 F.𝒟 (F.c κ o) (F.c κ (g • o)) := by
  have : F.c κ (g • o) = (F.c κ o).map (F.mapsDisks g) := κ.par_map (F.mapsDisks g) (F.a o)
  rw [this]; exact transports_map _ _

/-- **The canonical isomorphism** `g_a : α_{(a, v)} → α_{g ∗ (a, v)}` (p. 18). -/
def canon (κ : GluingProfile) (g : α.Aut) (o : F.O) :
    MarkedSurface.Iso (F.surf κ o) (F.surf κ (g • o)) :=
  MarkedSurface.glueIsoOf (MarkedSurface.autIso g) (F.mapsDisks g) (F.transports κ g o)
    (F.𝔡.symmetric g _ (F.v_mem o)) (F.marks_dom κ o)

/-- `g_a[p] = [g(p)]`. -/
lemma canon_proj (κ : GluingProfile) (g : α.Aut) (o : F.O) {p : α.X.S}
    (hp : p ∈ F.𝒟.dom (F.c κ o)) : (F.canon κ g o).φ (F.𝒟.proj (F.c κ o) p) =
      F.𝒟.proj (F.c κ (g • o)) (g.1.φ p) :=
  MarkedSurface.glueIsoOf_proj _ _ _ _ _ hp

lemma continuous_a : Continuous F.a :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

lemma continuous_c (κ : GluingProfile) : Continuous (F.c κ) := κ.continuous_par.comp F.continuous_a

/-- The gluing parameters are smooth functions of `(a, v)`. -/
lemma smoothGluingPar (o : F.O) : SmoothGluingPar (Subtype.val : F.O → F.Param) F.a o :=
  ⟨Prod.fst, contDiffAt_fst, Eventually.of_forall fun _ => rfl⟩

lemma smoothPar (κ : GluingProfile) (o : F.O) :
    SmoothPar (Subtype.val : F.O → F.Param) (F.c κ) o := (F.smoothGluingPar o).par κ

/-- **The canonical isomorphisms `g_a` depend smoothly on `(a, v)`.** -/
theorem coreSmoothAt_canon (κ : GluingProfile) (g : α.Aut) (o : F.O) :
    CoreSmoothAt F.𝒟 F.𝒟 (Subtype.val : F.O → F.Param) (F.c κ) (fun o => F.c κ (g • o))
      (fun o => (F.canon κ g o).φ) o :=
  coreSmoothAt_glueCIso (F.mapsDisks g) (F.transports κ g) F.agreesOn
    (fun o => F.agreesOn (g • o)) (fun o => F.𝔡.symmetric g _ (F.v_mem o))
    (F.continuous_c κ).continuousAt

/-- **The smooth dependence of `j(a, v)` on `(a, v)`**: lifted to `S` it is `j(v)`, a smooth
family. -/
lemma smoothJ (o : F.O) : SmoothJ F.𝔡.j o.1.2 := F.𝔡.smooth _ (F.v_mem o)

lemma proj_holo (κ : GluingProfile) (o : F.O) {p : α.X.S} (hp : p ∈ F.𝒟.dom (F.c κ o)) (v : E2) :
    (F.𝒟.plumb (F.c κ o)).dproj p ((F.𝔡.j o.1.2).J p v) =
      (F.surf κ o).X.j.J (F.𝒟.proj (F.c κ o) p) ((F.𝒟.plumb (F.c κ o)).dproj p v) :=
  SmallDiskStructure.proj_holo (F.agreesOn o) hp v

/-- `α ≅ α_{(0, 0)}`, by the projection. -/
def isoZero (κ : GluingProfile) : MarkedSurface.Iso α (F.surf κ 0) :=
  have hc : F.c κ 0 = 0 := κ.par_zero
  have e : α = α.withJ (F.𝔡.j 0) := by rw [F.𝔡.j_zero]; rfl
  ⟨⟨(F.𝒟.plumb (F.c κ 0)).projDiffeo
      (eq_univ_of_forall fun _ x h => absurd (by rw [hc]; rfl) h)
      (fun _ _ ⟨_, h⟩ => h.1 (by rw [hc]; rfl)), fun p => by
        have h := SmallDiskStructure.proj_holo (𝒟 := F.𝒟) (c := F.c κ 0) (F.agreesOn 0) (p := p)
          (fun x h => absurd (by rw [hc]; rfl) h)
        refine ContinuousLinearMap.ext fun v => ?_
        have h1 := h v
        have h2 : (F.𝔡.j (0 : F.O).1.2).J p = α.X.j.J p := congrArg (fun k => k.J p) F.𝔡.j_zero
        rw [h2] at h1
        exact h1,
      fun i => i.elim0, by
        ext e
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨x, hx⟩ := exists_nodeOf ⟨q, hq⟩
          refine ⟨x, by rw [hc]; rfl, ?_⟩
          have : q = s(x.1, (partner x).1) := by rw [← nodeOf_eq, hx]
          rw [this]; rfl
        · rintro ⟨x, -, rfl⟩
          exact ⟨s(x.1, (partner x).1), pair_mem x, rfl⟩⟩, fun _ => rfl⟩

lemma isoZero_apply (κ : GluingProfile) (p : α.X.S) :
    (F.isoZero κ).φ p = F.𝒟.proj (F.c κ 0) p := rfl

end LocalFamily

end GWMemoir.General

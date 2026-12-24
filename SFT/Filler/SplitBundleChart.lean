import SFT.Filler.RetractChart
import SFT.Filler.FilledVersion
import SFT.Orbit.StrongImprintingPullback
import SFT.Orbit.FamilyBundle

/-!
# Strong bundle charts from a splitting of a trivial strong bundle

A general criterion; compare Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 2.6.4, 3.1.3, 3.1.6, and Fish–Hofer, *Polyfold and SFT
Notes I* (arXiv 1806.07025), Definition 5.8.

Let `P : Y → X` be a strong bundle, `T` a second strong bundle over `X` with a chart `c₀`, `φ = c₀.φ : S → O`, whose image is `O × F`, and let
`K : P⁻¹(S) → T`, `L : T|_S → P⁻¹(S)` be strong bundle maps over the identity with `L ∘ K = id` (`BundleSplit`).

* **`BundleSplit.chart`**, **`BundleSplit.isChart`**: if `R` is a strong bundle retraction on `U ◁ F` with `r(U) = O` which represents `K ∘ L` over `O`, then
  `y ↦ c₀(K(y))` is a strong bundle chart of `P`, compatible with the atlas, with the image `R(U ◁ F)` and the inverse `L ∘ c₀⁻¹`.
* `pullTriv g F`: the trivial strong bundle over `X` with the fibre `F`, as the pull-back of `B ◁ F → B` along an sc-smooth `g : X → B`, `B` open in a
  finite-dimensional space; `pullTrivChart`: its charts over the charts of `X`.  Strong bundle maps from and to it are pull-backs of strong bundle maps from and to `B ◁ F`.
* **`SpliceSplit.chart`**, **`SpliceSplit.isChart`**: the case of a `SpliceFiller` and a chart of `X` given by `RetractData`: the retraction is `SpliceFiller.retr`.
* **`isScSmoothOn_section`**, **`SpliceSplit.isFilledVersion`**: a section with the principal part `b` in this chart is sc-smooth over `S`, and `SpliceFiller.fill` is a filled
  version of it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.MPolyfold Polyfold.StrongBundle

noncomputable section

namespace SFT.Filler

/-! ## 1. The chart of a splitting -/

section Split

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {Q : Z → X}
  [∀ x, AddCommGroup (Q ⁻¹' {x})] [∀ x, Module ℝ (Q ⁻¹' {x})]

/-- The passage to `[1]` for the images. -/
lemma mapsTo_shiftFiber {E F E' F' : ScBanach} {Φ : E 0 × F 0 → E' 0 × F' 0} {A : Set (E 0 × F 0)} {A' : Set (E' 0 × F' 0)} (h : MapsTo Φ A A')
    (hr : ∀ x ∈ A, x.2 ∈ range (F.toBase 1) → (Φ x).2 ∈ range (F'.toBase 1)) :
    MapsTo (shiftFiber (E := E) (F := F) (E' := E') (F' := F') Φ) (strongShiftOne A) (strongShiftOne A') := fun p hp => by
  change ((Φ (p.1, F.toBase 1 p.2)).1, F'.toBase 1 (Function.invFun (F'.toBase 1) (Φ (p.1, F.toBase 1 p.2)).2)) ∈ A'
  rw [Function.invFun_eq (hr _ hp ⟨p.2, rfl⟩)]
  exact h hp

/-- **A splitting of the strong bundle `T`**: `L ∘ K = id` on `P⁻¹(S)`, for strong bundle maps `K : B → T`, `L : T → B` over the domain `S` of the chart
`c₀` of `T`, whose image is `O × F`. -/
structure BundleSplit (B : StrongBundle PX P) (T : StrongBundle PX Q) (c₀ : StrongBundleChart PX Q) (K : Y → Z) (L : Z → Y) : Prop where
  mem : c₀ ∈ T.atlas.charts
  full : c₀.K = c₀.φ.model.O ×ˢ univ
  smooth_K : IsStrongBundleMapOn B T id K c₀.φ.source
  smooth_L : IsStrongBundleMapOn T B id L c₀.φ.source
  LK : ∀ y, P y ∈ c₀.φ.source → L (K y) = y

namespace BundleSplit

variable {B : StrongBundle PX P} {T : StrongBundle PX Q} {c₀ : StrongBundleChart PX Q} {K : Y → Z} {L : Z → Y} (h : BundleSplit B T c₀ K L)
  {U : Set (c₀.φ.model.E 0)} {R : c₀.φ.model.E 0 × c₀.F 0 → c₀.φ.model.E 0 × c₀.F 0} (hU : IsRelOpenInQuadrant c₀.φ.model.E c₀.φ.model.C U)
  (hR : IsStrongBundleRetraction U R) (hO : (hR.baseRetraction hU).retract = c₀.φ.model.O)
  (hKL : ∀ z, Q z ∈ c₀.φ.source → c₀ (K (L z)) = R (c₀ z))

include h in
lemma proj_K {y : Y} (hy : P y ∈ c₀.φ.source) : Q (K y) = P y := h.smooth_K.covers hy

include h in
lemma proj_L {z : Z} (hz : Q z ∈ c₀.φ.source) : P (L z) = Q z := h.smooth_L.covers hz

include hU hR hO in
lemma fst_R_mem {q : c₀.φ.model.E 0 × c₀.F 0} (hq : q ∈ U ×ˢ (univ : Set (c₀.F 0))) : (R q).1 ∈ c₀.φ.model.O ∧ R (R q) = R q := by
  refine ⟨?_, hR.idem q hq⟩
  rw [← hO]
  exact ⟨q.1, hq.1, hR.fst_independent q.1 hq.1 _ _⟩

include h in
lemma symm_mem {p : c₀.φ.model.E 0 × c₀.F 0} (hp : p.1 ∈ c₀.φ.model.O) :
    Q (c₀.toPartialEquiv.symm p) ∈ c₀.φ.source ∧ c₀ (c₀.toPartialEquiv.symm p) = p := by
  have h1 : p ∈ c₀.toPartialEquiv.target := by
    rw [c₀.target_eq]; exact (h.full ▸ (⟨hp, mem_univ _⟩ : p ∈ c₀.φ.model.O ×ˢ univ) : p ∈ c₀.K)
  have h2 := c₀.toPartialEquiv.map_target h1
  rw [c₀.source_eq] at h2
  exact ⟨h2, c₀.toPartialEquiv.right_inv h1⟩

/-- **The strong bundle chart** `y ↦ c₀(K(y))` with the retraction `R`. -/
def chart : StrongBundleChart PX P where
  φ := c₀.φ
  isChart := c₀.isChart
  F := c₀.F
  U := U
  R := R
  relOpen := hU
  isRetraction := hR
  base_retract := hO
  toPartialEquiv :=
    { toFun := fun y => c₀ (K y)
      invFun := fun p => L (c₀.toPartialEquiv.symm p)
      source := P ⁻¹' c₀.φ.source
      target := R '' (U ×ˢ univ)
      map_source' := fun y hy => by
        have h1 : Q (K y) ∈ c₀.φ.source := by rw [h.proj_K hy]; exact hy
        have h2 := hKL (K y) h1
        rw [h.LK y hy] at h2
        refine ⟨c₀ (K y), ⟨?_, mem_univ _⟩, h2.symm⟩
        rw [c₀.covers _ (by rw [c₀.source_eq]; exact h1)]
        have h3 := c₀.φ.mapsTo_model _ h1
        rw [← hO] at h3
        exact (hR.baseRetraction hU).retract_subset h3
      map_target' := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := hp
        have h1 := (h.symm_mem (fst_R_mem hU hR hO hq).1).1
        change P (L _) ∈ c₀.φ.source
        rw [h.proj_L h1]; exact h1
      left_inv' := fun y hy => by
        have h1 : Q (K y) ∈ c₀.φ.source := by rw [h.proj_K hy]; exact hy
        change L (c₀.toPartialEquiv.symm (c₀.toPartialEquiv (K y))) = y
        rw [c₀.toPartialEquiv.left_inv (by rw [c₀.source_eq]; exact h1), h.LK y hy]
      right_inv' := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := hp
        obtain ⟨h1, h2⟩ := h.symm_mem (fst_R_mem hU hR hO hq).1
        rw [hKL _ h1, h2, (fst_R_mem hU hR hO hq).2] }
  source_eq := rfl
  target_eq := rfl
  continuousOn_toFun := by
    refine c₀.continuousOn_toFun.comp h.smooth_K.isScSmoothOn.continuousOn fun y hy => ?_
    rw [c₀.source_eq, mem_preimage, h.proj_K hy]; exact hy
  continuousOn_invFun := by
    have h0 : ∀ p ∈ R '' (U ×ˢ (univ : Set (c₀.F 0))), p.1 ∈ c₀.φ.model.O := by
      rintro _ ⟨q, hq, rfl⟩; exact (fst_R_mem hU hR hO hq).1
    refine h.smooth_L.isScSmoothOn.continuousOn.comp (c₀.continuousOn_invFun.mono fun p hp => ?_) fun p hp => (h.symm_mem (h0 p hp)).1
    rw [c₀.target_eq]; exact (h.full ▸ (⟨h0 p hp, mem_univ _⟩ : p ∈ c₀.φ.model.O ×ˢ univ) : p ∈ c₀.K)
  covers y hy := by
    have h1 : Q (K y) = P y := h.proj_K hy
    change (c₀ (K y)).1 = _
    rw [c₀.covers _ (by rw [c₀.source_eq, mem_preimage, h1]; exact hy), h1]
  fiber_linear x hx := by
    obtain ⟨M, hM⟩ := h.smooth_K.fiber_linear x hx
    have h1 := c₀.fiber_linear x hx
    refine ⟨fun v w => ?_, fun a v => ?_⟩
    · change (c₀ (K _)).2 = (c₀ (K _)).2 + (c₀ (K _)).2
      rw [← hM, ← hM, ← hM, map_add]; exact h1.map_add _ _
    · change (c₀ (K _)).2 = a • (c₀ (K _)).2
      rw [← hM, ← hM, map_smul]; exact h1.map_smul _ _

/-- **It is compatible with the atlas.** -/
theorem isChart : B.IsChart (h.chart hU hR hO hKL) := fun c' hc' => by
  set c := h.chart hU hR hO hKL with hc
  set t : Set X := c₀.φ.source ∩ c'.φ.source with ht
  have hto : IsOpen t := c₀.φ.isOpen_source.inter c'.φ.isOpen_source
  have k1 := h.smooth_K.isStrongRep hc' h.mem hto inter_subset_right inter_subset_left fun x hx => hx.1
  have k2 := h.smooth_L.isStrongRep h.mem hc' hto inter_subset_left inter_subset_left fun x hx => hx.2
  have e1 : c'.toPartialEquiv '' (P ⁻¹' t) = c'.overlap c := by
    refine congrArg (c'.toPartialEquiv '' ·) ?_
    rw [c'.source_eq, c.source_eq]
    exact Set.ext fun y => and_comm
  have e2 : c.overlap c' ⊆ c₀.toPartialEquiv '' (Q ⁻¹' t) := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rw [c'.source_eq] at hy'
    refine ⟨K y, ?_, rfl⟩
    rw [mem_preimage, h.proj_K hy]; exact ⟨hy, hy'⟩
  have hB := B.continuous
  have m1 : MapsTo (c'.transition c) (c'.overlap c) (c.overlap c') := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rw [c'.transition_apply c hy]; exact ⟨y, ⟨hy', hy⟩, rfl⟩
  have m2 : MapsTo (c.transition c') (c.overlap c') (c'.overlap c) := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rw [c.transition_apply c' hy]; exact ⟨y, ⟨hy', hy⟩, rfl⟩
  have r1 : ∀ x ∈ c'.overlap c, x.2 ∈ range (c'.F.toBase 1) → (c'.transition c x).2 ∈ range (c.F.toBase 1) := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ hr
    rw [c'.transition_apply c hy]
    exact k1.range y (by rw [c'.source_eq] at hy; exact ⟨hy', hy⟩) hr
  have r2 : ∀ x ∈ c.overlap c', x.2 ∈ range (c.F.toBase 1) → (c.transition c' x).2 ∈ range (c'.F.toBase 1) := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ hr
    rw [c.transition_apply c' hy]
    have h1 := k2.range (K y) (by rw [h.proj_K hy]; rw [c'.source_eq] at hy'; exact ⟨hy, hy'⟩) hr
    rwa [h.LK y hy] at h1
  refine ⟨?_, ?_, ?_, ?_, r2, r1⟩
  · exact ⟨m2, (k2.zero.mono_source (c₀.isScRetract_image_preimage inter_subset_left hto) e2).comp_isScSmooth⟩
  · have k := k1.zero
    rw [e1] at k
    exact ⟨m1, k.comp_isScSmooth⟩
  · exact ⟨mapsTo_shiftFiber m2 r2, (k2.one.mono_source (c₀.isScRetract_one_image_preimage inter_subset_left hto) fun p hp => e2 hp).comp_isScSmooth⟩
  · have k := k1.one
    rw [e1] at k
    exact ⟨mapsTo_shiftFiber m1 r1, k.comp_isScSmooth⟩

end BundleSplit

end Split

/-! ## 2. The trivial strong bundle over an M-polyfold -/

section Triv

universe u v

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B₀ : Set W} (hB : IsOpen B₀) (b₀ : B₀)
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} (G : ScBanach)
  {g : X → B₀} (hg : PX.IsScSmoothMap (openBase hB b₀) g)

/-- The total space of the trivial strong bundle over `X` with the fibre `G`, written as the pull-back of `B₀ ◁ G` along `g`. -/
abbrev TrivOver (G : ScBanach) (g : X → B₀) : Type u := pullbackSpace (trivProj B₀ G) g

/-- The point `(x, ξ)`. -/
def TrivOver.mk {G : ScBanach} {g : X → B₀} (x : X) (ξ : G 0) : TrivOver G g := ⟨(x, (g x, ξ)), rfl⟩

lemma TrivOver.eq_mk {G : ScBanach} {g : X → B₀} (z : TrivOver G g) : z = TrivOver.mk z.1.1 z.1.2.2 :=
  Subtype.ext (Prod.ext rfl (Prod.ext (show z.1.2.1 = g z.1.1 from z.2) rfl))

variable [ParacompactSpace (TrivOver G g)]

/-- **The trivial strong bundle** `X ◁ G → X`. -/
abbrev pullTriv : StrongBundle PX (pullbackProj (trivProj B₀ G) g) := (trivB hB b₀ G).pullback hg

variable {E : ScBanach} {C Ω : Set (E 0)} {R : E 0 → E 0} {π : E 0 → X} {S : Set X} {F : X → E 0} (h : RetractData PX C Ω R π S F)

omit [ParacompactSpace (TrivOver G g)] in
/-- The data of the chart of `X ◁ G` over the chart of `RetractData`. -/
def pullTrivData : PullbackChartData (openBase hB b₀) (trivProj B₀ G) PX g where
  c := trivChart hB b₀ G
  ψ := h.chart
  isChart := h.isChart
  mapsTo := fun _ _ => mem_univ _
  RZ := h.chart.model.isScRetract.choose
  RZ_retract := h.chart.model.isScRetract.choose_spec
  smooth := by
    have h1 := hg.smooth h.chart (trivChart hB b₀ G).φ h.isChart (trivChart hB b₀ G).isChart h.chart.source h.chart.isOpen_source
      (fun x hx => ⟨mem_univ _, hx⟩) fun _ _ => mem_univ _
    have e : h.chart '' h.chart.source = h.chart.model.O := h.chart.toPartialEquiv.image_source_eq_target.trans h.chart.target_eq
    rwa [e] at h1

omit [ParacompactSpace (TrivOver G g)] in
/-- **The chart of `X ◁ G`** over the chart of `RetractData`: `(x, ξ) ↦ (F(x), ξ)`. -/
def pullTrivChart (q₀ : TrivOver G g) : StrongBundleChart PX (pullbackProj (trivProj B₀ G) g) := (pullTrivData hB b₀ G hg h).toChart q₀

theorem pullTrivChart_mem (q₀ : TrivOver G g) : pullTrivChart hB b₀ G hg h q₀ ∈ (pullTriv hB b₀ G hg).atlas.charts := by
  exact StrongBundle.toChart_mem_pullback_atlas _ _ (trivChart_mem hB b₀ G) _

omit [ParacompactSpace (TrivOver G g)] in
theorem pullTrivChart_K (q₀ : TrivOver G g) : (pullTrivChart hB b₀ G hg h q₀).K = h.chart.model.O ×ˢ (univ : Set (G 0)) := by
  refine (pullTrivData hB b₀ G hg h).image_eq_Kg.trans (Set.ext fun p => ?_)
  constructor
  · rintro ⟨h1, -⟩; exact ⟨(pullTrivData hB b₀ G hg h).RZ_retract ▸ h1, mem_univ _⟩
  · rintro ⟨h1, -⟩
    refine ⟨(pullTrivData hB b₀ G hg h).RZ_retract.symm ▸ h1, ?_⟩
    have h2 := (pullTrivData hB b₀ G hg h).smooth.mapsTo h1
    exact ⟨(_, p.2), ⟨h2, mem_univ _⟩, rfl⟩

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- A strong bundle map to `X ◁ G` over the identity is given by its fibre component. -/
theorem isStrongBundleMapOn_to_pullTriv {k : Y → G 0} {V : Set X}
    (hk : IsStrongBundleMapOn B (trivB hB b₀ G) g (fun y => ((g (P y), k y) : TrivTot B₀ G)) V) :
    IsStrongBundleMapOn B (pullTriv hB b₀ G hg) id (fun y => TrivOver.mk (P y) (k y)) V :=
  isStrongBundleMapOn_to_pullback (l := id) (trivB hB b₀ G) hg ((isScSmoothMap_id (P := PX)).mono hk.isOpen (subset_univ _)) (fun _ _ => rfl) hk

end Triv

/-! ## 3. The chart of a splicing with a filler -/

section Splice

universe u v

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B₀ : Set W} {hB : IsOpen B₀} {b₀ : B₀}
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {G : ScBanach}
  {g : X → B₀} {hg : PX.IsScSmoothMap (openBase hB b₀) g} [ParacompactSpace (TrivOver G g)]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {W₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] {E : ScBanach} {S : SpliceFiller W₁ E G}
  {Ω : Set (((ScBanach.const W₁).prod E) 0)} {R : ((ScBanach.const W₁).prod E) 0 → ((ScBanach.const W₁).prod E) 0} {π : ((ScBanach.const W₁).prod E) 0 → X}
  {S₀ : Set X} {F : X → ((ScBanach.const W₁).prod E) 0} {h : RetractData PX (S.C ×ˢ (univ : Set (E 0))) Ω R π S₀ F}
  {V : Set (W₁ × E 0)} {h₀ : E 0} {k : Y → G 0} {l : X → G 0 → Y}

variable (hB b₀ hg B S h V h₀ k l) in
/-- **The data of a strong bundle chart over the chart of `RetractData` with the splicing of `S`**: the image of the chart is the retract of
`(p, k) ↦ (p, π_p(h₀ + k) - h₀)`; the maps `y ↦ (P y, k(y))` and `(x, ξ) ↦ l_x(ξ)` are strong bundle maps between `Y` and the trivial strong bundle, and
`l_x(k(y)) = y`, `k(l_x(ξ)) = ρ_p ξ` for `F(x) = (p, ·)`. -/
structure SpliceSplit : Prop where
  quadrant : IsPartialQuadrant (ScBanach.const W₁) S.C
  isOpen : IsOpen V
  smooth_h₀ : ∀ m, h₀ ∈ range (E.toBase m)
  mem_O : ∀ x, x ∈ h.chart.model.O ↔ x ∈ S.cdom V h₀ ∧ StrongRetr.r (S.retr h₀) x = x
  smooth_k : IsStrongBundleMapOn B (trivB hB b₀ G) g (fun y => ((g (P y), k y) : TrivTot B₀ G)) S₀
  smooth_l : IsStrongBundleMapOn (pullTriv hB b₀ G hg) B id (fun z => l z.1.1 z.1.2.2) S₀
  l_k : ∀ y, P y ∈ S₀ → l (P y) (k y) = y
  k_l : ∀ x ∈ S₀, ∀ ξ, k (l x ξ) = S.ρ (F x).1 0 ξ

namespace SpliceSplit

variable (H : SpliceSplit hB b₀ hg B S h V h₀ k l)

include H

lemma bundleSplit (q₀ : TrivOver G g) : BundleSplit B (pullTriv hB b₀ G hg) (pullTrivChart hB b₀ G hg h q₀)
    (fun y => TrivOver.mk (P y) (k y)) (fun z => l z.1.1 z.1.2.2) where
  mem := pullTrivChart_mem hB b₀ G hg h q₀
  full := pullTrivChart_K hB b₀ G hg h q₀
  smooth_K := isStrongBundleMapOn_to_pullTriv hB b₀ G hg H.smooth_k
  smooth_L := H.smooth_l
  LK := H.l_k

lemma retract_eq : ((S.isStrongBundleRetraction H.quadrant H.isOpen H.smooth_h₀).baseRetraction (SpliceFiller.relOpen h₀ H.quadrant H.isOpen)).retract =
    h.chart.model.O := by
  refine Set.ext fun x => (Iff.trans ?_ (H.mem_O x).symm)
  constructor
  · intro hx
    exact ⟨((S.isStrongBundleRetraction H.quadrant H.isOpen H.smooth_h₀).baseRetraction (SpliceFiller.relOpen h₀ H.quadrant H.isOpen)).retract_subset hx,
      ((S.isStrongBundleRetraction H.quadrant H.isOpen H.smooth_h₀).baseRetraction (SpliceFiller.relOpen h₀ H.quadrant H.isOpen)).apply_eq_self_of_mem_retract hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, h2⟩

lemma chart_eq {q₀ : TrivOver G g} (z : TrivOver G g) (hz : z.1.1 ∈ S₀) :
    pullTrivChart hB b₀ G hg h q₀ (TrivOver.mk (P (l z.1.1 z.1.2.2)) (k (l z.1.1 z.1.2.2))) = S.retr h₀ (pullTrivChart hB b₀ G hg h q₀ z) := by
  have h1 : P (l z.1.1 z.1.2.2) = z.1.1 := H.smooth_l.covers hz
  have h2 := ((H.mem_O _).1 (h.chart.mapsTo_model _ hz)).2
  change (F (P (l z.1.1 z.1.2.2)), k (l z.1.1 z.1.2.2)) = (StrongRetr.r (S.retr h₀) (F z.1.1), S.ρ (F z.1.1).1 0 z.1.2.2)
  rw [h1, H.k_l _ hz]
  exact Prod.ext h2.symm rfl

/-- **The strong bundle chart** `y ↦ (F(P y), k(y))` of `Y`, with the strong bundle retraction `SpliceFiller.retr`. -/
def chart : StrongBundleChart PX P :=
  haveI q₀ : Nonempty (TrivOver G g) := ⟨TrivOver.mk (π h.nonempty.some) 0⟩
  (H.bundleSplit q₀.some).chart (SpliceFiller.relOpen h₀ H.quadrant H.isOpen) (S.isStrongBundleRetraction H.quadrant H.isOpen H.smooth_h₀) H.retract_eq
    fun z hz => H.chart_eq z hz

/-- **It is compatible with the strong bundle structure.** -/
theorem isChart : B.IsChart H.chart := BundleSplit.isChart _ _ _ _ _

lemma chart_apply (y : Y) : H.chart y = (F (P y), k y) := rfl

lemma chart_φ : H.chart.φ = h.chart := rfl

lemma chart_U : H.chart.U = S.cdom V h₀ := rfl

lemma chart_R : H.chart.R = S.retr h₀ := rfl

lemma principal_eq (f : X → Y) (x : ((ScBanach.const W₁).prod E) 0) : H.chart.principal f x = k (f (π x)) := rfl

end SpliceSplit

end Splice

/-! ## 4. Sections -/

section Sections

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}

/-- **A section is sc-smooth over the domain of a strong bundle chart** if its principal part is the restriction of an sc-smooth map on `U`. -/
theorem isScSmoothOn_section {c : StrongBundleChart PX P} (hc : B.IsChart c) {f : X → Y} (hf : ∀ x ∈ c.φ.source, P (f x) = x)
    {b : c.φ.model.E 0 → c.F 0} (hb : IsScSmooth c.U b) (hfb : ∀ z ∈ c.φ.model.O, c.principal f z = b z) :
    PX.IsScSmoothOn B.toMPolyfold0 f c.φ.source := by
  have e : c.φ '' c.φ.source = c.φ.model.O := c.φ.toPartialEquiv.image_source_eq_target.trans c.φ.target_eq
  have h1 : ∀ z ∈ c.φ.model.O, c (f (c.φ.symm z)) = (z, b z) := fun z hz => by
    have h2 := c.φ.symm_mapsTo hz
    refine Prod.ext ?_ (hfb z hz)
    rw [c.covers _ (c.mem_source_of_mem_base (by rw [hf _ h2]; exact h2)), hf _ h2, c.φ.apply_symm_apply hz]
  refine isScSmoothOn_of_exists_charts c.φ.isOpen_source fun x hx => ⟨c.φ, c.toMChart B.continuous, c.φ.source, c.isChart, hc.toMChart,
    c.φ.isOpen_source, hx, fun x hx => ⟨hx, hx⟩, fun x hx => c.mem_source_of_mem_base (by rw [hf x hx]; exact hx), ?_⟩
  rw [e]
  have hO : IsScRetract c.φ.model.E c.φ.model.C c.φ.model.O := c.φ.model.isScRetract
  refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun z hz => ?_, c.isRetraction.baseRetraction c.relOpen, c.base_retract, ?_⟩
  · have h2 := c.φ.symm_mapsTo hz
    exact (c.toMChart B.continuous).mapsTo_model _ (c.mem_source_of_mem_base (by change P (f (c.φ.symm z)) ∈ _; rw [hf _ h2]; exact h2))
  · set r := c.isRetraction.baseRetraction c.relOpen
    have hd := c.relOpen.isScDomain
    refine (r.isScSmooth.scPair hd (IsScSmooth.comp hd hd hb r.isScSmooth fun z hz => r.mapsTo hz)).congr hd fun z hz => ?_
    exact (h1 _ (c.base_retract ▸ r.apply_mem_retract hz)).symm

variable {W₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁] {E G : ScBanach} {S : SpliceFiller W₁ E G} {V : Set (W₁ × E 0)} {h₀ : E 0}

/-- On the image of the chart the filled section is the section. -/
lemma fill_of_fixed {b : W₁ × E 0 → G 0} {x : ((ScBanach.const W₁).prod E) 0} (hx : x ∈ S.cdom V h₀) (h : StrongRetr.r (S.retr h₀) x = x) :
    S.fill b h₀ x = b (SpliceFiller.tr h₀ x) := by
  have e : S.base (SpliceFiller.tr h₀ x) = SpliceFiller.tr h₀ x := by rw [← SpliceFiller.tr_r, h]
  have e2 : S.G x.1 0 (h₀ + x.2) = 0 := by
    have e3 : S.π x.1 0 (h₀ + x.2) = h₀ + x.2 := congrArg Prod.snd e
    rw [← e3]; exact S.G_π _ ⟨hx.2.1, hx.1⟩ _
  change b (S.base (SpliceFiller.tr h₀ x)) + S.G x.1 0 (h₀ + x.2) = _
  rw [e, e2, add_zero]

/-- **Filled versions in the chart of a splicing**: if `g` is a filled version of `b` for the retraction `SpliceFiller.retr` and the principal part of `f`
in the chart `SpliceSplit.chart` is `b` on the image, then `g` is a filled version of the principal part. -/
theorem SpliceSplit.isFilledVersion {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B₀ : Set W} {hB : IsOpen B₀} {b₀ : B₀}
    {g : X → B₀} {hg : PX.IsScSmoothMap (openBase hB b₀) g} [ParacompactSpace (TrivOver G g)]
    {Ω : Set (((ScBanach.const W₁).prod E) 0)} {R : ((ScBanach.const W₁).prod E) 0 → ((ScBanach.const W₁).prod E) 0} {π : ((ScBanach.const W₁).prod E) 0 → X}
    {S₀ : Set X} {F : X → ((ScBanach.const W₁).prod E) 0} {h : RetractData PX (S.C ×ˢ (univ : Set (E 0))) Ω R π S₀ F}
    {k : Y → G 0} {l : X → G 0 → Y} (H : SpliceSplit hB b₀ hg B S h V h₀ k l) {b φ : ((ScBanach.const W₁).prod E) 0 → G 0}
    {hz : (0 : ((ScBanach.const W₁).prod E) 0) ∈ S.cdom V h₀}
    (hfill : IsFilledVersion (SpliceFiller.relOpen h₀ H.quadrant H.isOpen) (S.isStrongBundleRetraction H.quadrant H.isOpen H.smooth_h₀) hz b φ) {f : X → Y}
    (hb : ∀ x ∈ h.chart.model.O, k (f (π x)) = b x) :
    IsFilledVersion H.chart.relOpen H.chart.isRetraction hz (H.chart.principal f) φ :=
  ⟨hfill.isScSmooth, hfill.filler.congr_left _ _ _ fun x hx => (hb x (H.retract_eq ▸ hx)).symm⟩

end Sections

end SFT.Filler

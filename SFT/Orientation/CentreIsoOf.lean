import SFT.Orientation.CentreFloorIso
import SFT.Orientation.FloorPieceIso

/-!
# The isomorphism of the curves of a floor over a given isomorphism of the floor

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `S` be the choices at an object `x` over a building `v` with one floor, `T` a trivialization at `x`, and `f_v` an isomorphism of `v` with the building over `x` in `T`. The isomorphism of the curves of a floor with the surface of the chart of `S` has to belong to this `f_v`, since the variations and the forms of the floor are compared by `f_v`.

* `CentreSetup.IsCentreIso`: the isomorphism `G` of the centre of the chart of `S` with the building over `x` in `T`, by its values on the points. It exists (`CentreSetup.exists_isCentreIso`) and is unique (`CentreSetup.IsCentreIso.unique`).
* `CentreSetup.IsCentreIso.rel`: `f_v` followed by `G⁻¹` carries the decoration `d` to the one of `S`.
* `CentreSetup.HasCurveIsoOf`: `CentreSetup.HasCurveIso` for a given isomorphism `f_S` of `v` with the centre. **`CentreSetup.IsCentreIso.hasCurveIso_low`**, **`CentreSetup.IsCentreIso.hasCurveIso_upp`**: it holds for the floors of a joined building and `f_S = G⁻¹ ∘ f_v`, `f_S = G⁻¹ ∘ f_u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface Building EndSystem ChartData Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}


section Deco

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet}

/-- At the centre the transport of the decorations is the action of the isomorphism `y ↦ pr y`. -/
theorem exists_iso_transport_pr (X : ChartData δ) {p : X.Sp 0} (hp : p ∈ X.O) (h : p = X.center) :
    ∃ f : Iso (bld X.hB) (X.glued p hp), (∀ y, f.φ.φ y = ChartData.pr p y) ∧ ∀ c : DecoClass bp (bld X.hB), DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f c = ChartData.transport bp hp c := by
  subst h
  obtain ⟨F, hF⟩ := X.exists_isoCenter
  refine ⟨F, hF, fun c => ?_⟩
  refine congrArg (fun e : DecoClass bp (bld X.hB) ≃ DecoClass bp (X.glued X.center hp) => e c) (DecoMap.map_congr (decoMap bp hp) (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt F) (fun y _ => hF y) fun y _ v => ⟨1, one_pos, ?_⟩)
  rw [one_smul, decoMap_L_center]
  exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (D_centre X hF y)

/-- **The isomorphism of the centre of the chart of `S` with the building over `x` in a trivialization `T`**: the identity of the points, `y ↦ pr y`, followed by the change of the trivialization. It is determined by this formula. -/
def CentreSetup.IsCentreIso (S : CentreSetup a 𝔉 bp hx) (T : ChartTriv a x₀) (hy : x ∈ T.V) (G : Iso (bld S.T.i.X.hB) (T.bld x)) : Prop :=
  ∀ y, G.φ.φ y = (ChartTriv.morIso (T := S.T) (T' := T) (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T.mem hy).φ.φ (ChartData.pr (S.T.pt x).1 y)

/-- **It exists, and it carries the decorations at the centre to those at `x`.** -/
theorem CentreSetup.exists_isCentreIso (S : CentreSetup a 𝔉 bp hx) (T : ChartTriv a x₀) (hy : x ∈ T.V) :
    ∃ G : Iso (bld S.T.i.X.hB) (T.bld x), S.IsCentreIso T hy G ∧ ∀ c : DecoClass bp (bld S.T.i.X.hB), DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt G c = ModelDeco.inTriv T hy ((ModelDeco.inTriv S.T S.T.mem).symm (ChartData.transport bp (S.T.pt x).2 c)) := by
  obtain ⟨h0, hp, hh⟩ := exists_iso_transport_pr (bp := bp) S.T.i.X (S.T.pt x).2 S.centred
  let g : (S.T.bld x).Iso (T.bld x) := ChartTriv.morIso (T := S.T) (T' := T) (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T.mem hy
  have key : ∀ c : DecoClass bp (S.T.bld x), ModelDeco.inTriv T hy ((ModelDeco.inTriv S.T S.T.mem).symm c) = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt g c := fun c => by
    have h1 := ModelDeco.inTriv_act (bp := bp) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T T S.T.mem hy ((ModelDeco.inTriv S.T S.T.mem).symm c)
    rw [ModelDeco.act_unit, Equiv.apply_symm_apply] at h1
    exact h1
  refine ⟨h0.trans g, fun y => congrArg g.φ.φ (hp y), fun c => ?_⟩
  rw [key, ← hh]
  exact DecoClass.mapIso_trans _ _ _ _ _ c

/-- **It is unique.** -/
theorem CentreSetup.IsCentreIso.unique {S : CentreSetup a 𝔉 bp hx} {T : ChartTriv a x₀} {hy : x ∈ T.V} {G G' : Iso (bld S.T.i.X.hB) (T.bld x)} (h : S.IsCentreIso T hy G) (h' : S.IsCentreIso T hy G') : G = G' :=
  Building.Iso.ext (NodedSurface.Iso.ext fun y => (h y).trans (h' y).symm)

/-- **The decoration of `S` read in `v`**: if `S` has the decoration `f_v d`, then `f_v` followed by the inverse of the isomorphism `G` with the centre carries `d` to the decoration of `S`. -/
theorem CentreSetup.IsCentreIso.rel {S : CentreSetup a 𝔉 bp hx} {T : ChartTriv a x₀} {hy : x ∈ T.V} {G : Iso (bld S.T.i.X.hB) (T.bld x)} (h : S.IsCentreIso T hy G) {v : Building H 3 (δ.δ 0).δ} (fv : Iso v (T.bld x)) {d : NumDeco bp v}
    (hS : S.deco = (ModelDeco.inTriv T hy).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.cls)) : (DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt (fv.trans G.symm)).Rel d S.d := by
  obtain ⟨G', h1, h2⟩ := S.exists_isCentreIso (bp := bp) T hy
  obtain rfl := h.unique h1
  have hG : (fv.trans G.symm).trans G = fv := Building.Iso.ext (NodedSurface.Iso.ext fun z => G.φ.φ.apply_symm_apply _)
  refine (DecoClass.mapIso_mk_iff _ _ _ _).1 ((DecoClass.mapIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt G).injective ?_)
  rw [← DecoClass.mapIso_trans, hG, h2]
  exact ((Equiv.eq_symm_apply _).1 hS).symm

/-- **The isomorphism of the curves of the part `i` with the surface of the chart of `S`, over a given isomorphism `f_S`** of `v` with the centre of the chart, with all its properties: `HasCurveIso` for this `f_S`. -/
def CentreSetup.HasCurveIsoOf (S : CentreSetup a 𝔉 bp hx) (X : ChartData δ) (i : Bool) {v β : Building H 3 (δ.δ 0).δ} (fS : Iso v S.T.i.X.centreBuilding) (g : Iso X.centreBuilding β) (φ₀ : v.dom.S → β.dom.S) (d : NumDeco bp v) (ρ : X.Srf.S → E2) : Prop :=
  ∃ (e : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf) (hc : CompatOn e ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) (r : ℝ)
    (ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (e.φ z) + (fun _ => r) z)
    (hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (e.φ z))
    (l₀ : List ((X.partLev i).cylPart.sys true).Γ),
    (∀ y, ∀ z, e.φ z = fS.φ.φ y → φ₀ y = g.φ.φ (X.floorPart.val i ((X.partLev i).cylPart.val true z))) ∧ l₀.Nodup ∧ (∀ x, x ∈ l₀) ∧
    l₀.map (fun x => (g.φ.φ (X.floorPart.val i ((X.partLev i).cylPart.val true x.1)) : β.dom.S)) = d.toDeco.ends.map (fun y => φ₀ y) ∧
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : Q → κ → ℝ} (𝒜 : SFT.Fredholm.Ambient J Φ) (h₀ : ((X.partLev i).cylPart.sys true).IsSmoothCylMap J.Jtilde (fun z => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z))) fun z => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z))),
      S.l = l₀.map (along_map hc 𝒜 (IsLocallyConstant.const r) ha hu h₀ S.h).pt ∧
      ∀ {𝒪 : OrbitData ((X.partLev i).cylPart.sys true) J (fun z => X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z))) fun z => X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z))},
        𝒪.Marked (fun z => ρ (X.floorPart.val i ((X.partLev i).cylPart.val true z))) → ∀ x, Angle (𝒪.φ x) (e.chart (S.𝒪.φ ((along_map hc 𝒜 (IsLocallyConstant.const r) ha hu h₀ S.h).pt x))) 0

/-- **It exists**, for every isomorphism `f_S` which carries `d` to the decoration of `S`. -/
theorem CentreSetup.hasCurveIsoOf (S : CentreSetup a 𝔉 bp hx) (X : ChartData δ) (ht : X.B.top = 1) (i : Bool) {v γ β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) {ι : v.dom.S → γ.dom.S} (hι : BuildingData.Agree ι v.data γ.data (cond i 1 0)) (htm : ∀ y t, tm v.dom γ.dom ι y t = t)
    (hr : range ι = γ.floorPart (cond i 1 0)) (g : Iso X.centreBuilding β) (f : Iso γ β) (fS : Iso v S.T.i.X.centreBuilding) {d : NumDeco bp v} (hS : (DecoMap.ofIso (bp := bp) le_rfl (δ.δ 0).pos (δ.δ 0).lt fS).Rel d S.d)
    {ρ : X.Srf.S → E2} {ρβ : β.dom.S → E2} (h1 : ∀ x ∈ X.B.punct, ∃ r : ℝ, 0 < r ∧ ρβ (g.φ.φ x) = r • g.φ.D x (ρ x)) (h2 : ∀ y, ρβ (f.φ.φ (ι y)) = f.φ.D (ι y) (d.ray y)) : S.HasCurveIsoOf X i fS g (fun y => f.φ.φ (ι y)) d ρ := by
  have hκ := isPartOf_curves X i
  obtain ⟨τ, hτ⟩ := exists_iso_curves X ht i hι hr g f
  have hc := hκ.compatOn hι hτ fS
  obtain ⟨r, ha⟩ := hκ.exists_shift hι hτ fS hv
  have hu := fun z (hz : z ∉ ((X.partLev i).cylPart.sys true).pts) => hκ.map_u hι hτ fS hz
  have hem : S.d.toDeco.ends = d.toDeco.ends.map fS.φ.φ := (congrArg₂ (· ++ ·) hS.2.1 hS.1).trans List.map_append.symm
  have hfree : ∀ y ∈ v.data.punct, v.IsFree y := fun y hy => isFree_of_mem_punct hv hy
  obtain ⟨l₀, l1, l2, l3⟩ := exists_order hc S.nodup S.all
  have l4 : l₀.map (fun x => τ.φ x.1) = d.toDeco.ends := by
    refine List.map_injective_iff.2 fS.φ.φ.injective ?_
    exact (List.map_map ..).trans (l3.symm.trans (Eq.trans S.order hem))
  refine ⟨τ.trans fS.φ, hc, r, ha, hu, l₀, fun y z hz => ?_, l1, l2, ?_, fun 𝒜 h₀ => ⟨order_eq hc 𝒜 (IsLocallyConstant.const r) ha hu h₀ S.h l3, fun hm => ?_⟩⟩
  · obtain rfl : τ.φ z = y := fS.φ.φ.injective hz
    exact hτ z
  · rw [← l4, List.map_map]
    exact List.map_congr_left fun x _ => (hτ x.1).symm
  · exact angle_of_marked hc _ (IsLocallyConstant.const r) ha hu h₀ S.h hm S.marked fun z hz => hκ.ray hι htm hτ fS (ρw := S.d.ray) h1 h2 (fun y hy => hS.2.2.2 y (hfree y hy)) hz

section Join

variable {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u} {eβ : Deco bp β} (X : ChartData δ) (g : Iso X.centreBuilding β)
  {ρ : X.Srf.S → E2} (h1 : ∀ x ∈ X.B.punct, ∃ r : ℝ, 0 < r ∧ eβ.ray (g.φ.φ x) = r • g.φ.D x (ρ x))

include h1 in
/-- **The lower floor of a joined building, for the isomorphism `f_v`**: the isomorphism of the curves lies over `f_v` followed by the inverse of the isomorphism `G` with the centre of the chart of `S`. -/
theorem CentreSetup.IsCentreIso.hasCurveIso_low {S : CentreSetup a 𝔉 bp hx} {T : ChartTriv a x₀} {hy : x ∈ T.V} {G : Iso (bld S.T.i.X.hB) (T.bld x)} (hG : S.IsCentreIso T hy G) (he : IsJoinDeco f d d' eβ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (fv : Iso v (T.bld x))
    (hS : S.deco = (ModelDeco.inTriv T hy).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fv d.num.cls)) : S.HasCurveIsoOf X false (fv.trans G.symm) g (fun y => f.φ.φ (Building.joinLow hv hu M y)) d.num ρ :=
  S.hasCurveIsoOf X (top_eq_one_of_join (f := f) g) false hv (agree_joinLow hv hu M) (fun y t => tm_joinLow y t) (range_joinLow hv hu M nv) g f _ (hG.rel fv hS) h1 he.ray_low

include h1 in
/-- **The upper floor of a joined building, for the isomorphism `f_u`.** -/
theorem CentreSetup.IsCentreIso.hasCurveIso_upp {S : CentreSetup a 𝔉 bp hx} {T : ChartTriv a x₀} {hy : x ∈ T.V} {G : Iso (bld S.T.i.X.hB) (T.bld x)} (hG : S.IsCentreIso T hy G) (he : IsJoinDeco f d d' eβ) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) (fu : Iso u (T.bld x))
    (hS : S.deco = (ModelDeco.inTriv T hy).symm (DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt fu d'.num.cls)) : S.HasCurveIsoOf X true (fu.trans G.symm) g (fun y => f.φ.φ (Building.joinUpp hv hu M y)) d'.num ρ :=
  S.hasCurveIsoOf X (top_eq_one_of_join (f := f) g) true hu (agree_joinUpp hv hu M) (fun y t => tm_joinUpp y t) (range_joinUpp hv hu M nu) g f _ (hG.rel fu hS) h1 he.ray_upp

end Join

end Deco

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasCurveIsoOf", "hasCurveIsoOf", "hasCurveIso_low", "hasCurveIso_upp", "exists_isCentreIso", "rel"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n

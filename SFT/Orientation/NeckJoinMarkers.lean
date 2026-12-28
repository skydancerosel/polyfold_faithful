import SFT.Orientation.NeckFreeMarkers
import SFT.Orientation.LimitDeco

/-!
# The markers of a glued building for the decoration of a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §8.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 1.9.

The decoration of a joined building has no numbering of the marked points, and the choices at a glued map use a decoration with a numbering. Every numbering may be taken: the coordinates of the building, the integers at the pairs and the conclusion depend on the decoration only.

* **`exists_angle_join`**: coordinates of the joined building which are adapted to its decoration at all punctures, and the conclusion of `CentreSetup.angle_glued` for them, for every numbering.
* `exists_centreSetup_join`: the choices at a glued map exist for the decoration, with the numbering `Deco.num`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm SFT.Glue

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open SFT.Orientation Building
open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame NeckSurf BuildingDisks NodedSurface SFT.Filler ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} 

section Centre

open Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet}
  {T : ChartTriv a x₀} {hyT : y ∈ T.V}

variable [IsEmpty (FloorNode T.i.X.B)] {𝒜' : Ambient J (emC T.i.X.L)} {h₀ : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}

/-- **The markers of a glued building for the decoration `e` of a joined building**, for every numbering `e₀` of the marked points. The integers at the pairs and the coordinates `𝒪` are chosen for `e` alone; they serve all families of glued maps, all objects `y` over them and all choices `S` at `y` for the image of `e₀`. -/
theorem exists_angle_join {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {Mb : PMatching v u} (hB : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hX : IsBasedAt T.i.X 𝔉) (hb : 𝔉.IsBased bp)
    {f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu Mb) (bld T.i.X.hB)} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp (bld T.i.X.hB)} (he : IsJoinDeco f d d' e) :
    ∃ (μ : Marking T.i.X) (𝒪 : OrbitData (endSystem δ T.i.X.hB).free J T.i.X.B.a T.i.X.B.u), μ.IsOf 𝔉 ∧ 𝒪.Uses 𝔉 0 ∧ IsPairData μ 𝒪 ∧ 𝒪.Marked e.ray ∧
      ∀ {M : ℕ} {ι : Fin M ≃ Pr T.i.X.B} {F : ∀ j, PairFrameAt 𝒜' h₀ j} {hk : ∀ c, (T.i.X.𝓕.𝔅.𝒟 c).AgreesOn (T.i.X.Y c).j} {κ : Type} {𝒢 : GluedMaps hk κ} {t : κ} {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy) {hyT : y ∈ T.V}
        {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (_ : S.IsIdOf hyT Φ₀) {e₀ : NumDeco bp (bld T.i.X.hB)} (_ : e₀.toDeco = e) (_ : S.deco = (ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls))
        (_ : 𝒢.mapOn t = chartMap (T.pt y).2) {w : GlPar T.i.X} (_ : (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w)) {g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf} {r : ℝ} (hS : (𝒢.mapOn t).IsoTo S.T.i.X g r)
        (_ : ∀ (x : S.T.i.X.Srf.S) (z : (NodedSurface.sigma T.i.X.Y).S), g.φ (𝒢.pr t z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z)
        {al : SurfLoc (mapBundle 𝒜' h₀.free) (mapBundle 𝒜' (𝒢.smooth t)) (mapTerm 𝒜' T.i.X.B.a T.i.X.B.u) (mapTerm 𝒜' (𝒢.a' t) (𝒢.u' t))} {N : NeckSurf (V := fun _ => SumV (GWMemoir.StdE (n - 1))) al (nbF ι F) (fun _ => sumCS (stdCS (n - 1))) (𝒢.R ι t)}
        (_ : ∀ y, al.τ.symm y = 𝒢.pr t y),
        (∀ i, Angle (al.τ.trans (𝒪.φ (N.allEnds.f i))) ((hS.pull 𝒜' (𝒢.smooth t) S.h S.𝒪).φ i) 0) ∧
          ∃ l : List (𝒢.W' t).Γ, l.Nodup ∧ (∀ i, i ∈ l) ∧ S.l.map Subtype.val = l.map (fun i => g.φ i.1) ∧ l.map (fun i => (N.allEnds.f i).1) = e.ends := by
  obtain ⟨μ, 𝒪, h1, h2, h3, h4⟩ := exists_orbitData_join (m := 0) hB hX hb he
  refine ⟨μ, 𝒪, h1, h2, h3, h4, ?_⟩
  intro M ι F hk κ 𝒢 t y hy S hyT Φ₀ hΦ e₀ h5 hd h6 w hw g r hS hl al N hτ
  subst h5
  exact S.angle_glued hΦ hd h6 hw hS hl (fun x _ => h4 x) hτ

variable {hk : ∀ c, (T.i.X.𝓕.𝔅.𝒟 c).AgreesOn (T.i.X.Y c).j} {κ : Type} {𝒢 : GluedMaps hk κ} {t : κ}

/-- **The choices at a glued map for a decoration without a numbering.** -/
theorem exists_centreSetup_join (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V) (hp : y ∈ floorSet a) (h1 : 𝒢.mapOn t = chartMap (T.pt y).2) (e : Deco bp (bld T.i.X.hB)) :
    ∃ (e₀ : NumDeco bp (bld T.i.X.hB)) (_ : e₀.toDeco = e) (S : CentreSetup a 𝔉 bp hy) (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)) (_ : S.IsIdOf hyT Φ₀) (_ : S.deco = (ModelDeco.inTriv T hyT).symm (transport bp (T.pt y).2 e₀.cls))
      (g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 (𝒢.mapOn t).1.1.1 (𝒢.mapOn t).1.2).Iso S.T.i.X.Srf) (r : ℝ) (_ : (𝒢.mapOn t).IsoTo S.T.i.X g r), ∀ (x : S.T.i.X.Srf.S) (z : (NodedSurface.sigma T.i.X.Y).S), g.φ (𝒢.pr t z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z :=
  ⟨e.num, rfl, exists_centreSetup_glued hn hb hy hyT hp h1 e.num⟩

end Centre

end SFT

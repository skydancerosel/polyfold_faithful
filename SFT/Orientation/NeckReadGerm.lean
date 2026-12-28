import SFT.Orientation.GermFamily
import SFT.Orientation.GermConsts
import SFT.Orientation.GermStab
import SFT.Orientation.NeckReadLetters

/-!
# The orientations of the glued maps at a floor germ, read on the two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

`GluedMaps.eventually_read_letters` compares the orientation of a glued map with those of the two floors, for one frame at each orbit and one order of the punctures. Here it is applied with the choices at a floor germ: the constants `GermConsts` of the necks, the stabilization `GermStab` of the centre and the family `GermGlued` of glued maps.

* **`GermConsts.exists_read_glued`**: for all small parameters the orientation of the glued map is that of the two floors, with an exponent of the sign of the joined building (`IsFaceExp`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

open Weyl

variable {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜}
  [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}

set_option maxHeartbeats 12800000 in
-- the statement contains the spaces of sections and forms at the centre and on the glued surfaces
/-- **The orientations of the glued maps at a floor germ, read on the two floors.** `σ` is the stabilization of the centre. The orders `l i` of the punctures of the floors are the words of the floors in the letters `φ` of the joined building. For all small parameters the orientation of the glued map is that of the two floors, with an exponent `m` of the sign of the joined building. -/
theorem GermConsts.exists_read_glued (𝔨 : GermConsts 𝔩 𝔫 hl hl') (σ : GermStab 𝔫) (𝔤 : GermGlued 𝔫) (hR : 𝔫.Reads 𝔤.w 𝔤.𝒟) [∀ t, DecidableEq (𝔤.𝒢.W' t).Γ] [∀ t, Fintype (𝔤.𝒢.W' t).Γ]
    {φ : CylLetter (v.dom.S ⊕ u.dom.S) → T.i.X.Srf.S} (hφ : IsLetters 𝔠.Φ d d' φ) (he : (freeWord M d d').map φ = 𝔠.e₀.ends)
    (hlu : (l true).map (fun y => T.i.X.floorPart.val true y.1) = (uppWord M d d').map φ) (hll : (l false).map (fun y => T.i.X.floorPart.val false y.1) = (lowWord M d d').map φ) :
    ∃ hS : (centreStab 𝔨.α σ.𝒮).Good (matchOp (rowOp (𝔨.c false) (floorSec 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map false) (T.i.X.floorPart.orbits 𝔠.orb false).hasOrbitEnds (le_refl 2) 0)) (rowOp (𝔨.c true) (floorSec 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map true) (T.i.X.floorPart.orbits 𝔠.orb true).hasOrbitEnds (le_refl 2) 0))),
      ∀ᶠ t in comap 𝔤.w (𝓝 0), ∀ {𝒪' : OrbitData (𝔤.𝒢.W' t) J (𝔤.𝒢.a' t) (𝔤.𝒢.u' t)} (hU' : 𝒪'.Uses 𝔉 0) (_ : ∀ i, Angle ((𝔤.al t).τ.trans (𝔠.𝒪.φ ((𝔤.N t).allEnds.f i))) (𝒪'.φ i) 0)
        {l' : List (𝔤.𝒢.W' t).Γ} (hn : l'.Nodup) (hn' : ∀ i, i ∈ l') (_ : l'.map (fun i => ((𝔤.N t).allEnds.f i).1) = 𝔠.e₀.ends),
        ∃ m : ℕ, IsFaceExp M d d' (bld T.i.X.hB) φ 𝔉.orbPar m ∧
          ∀ h' : (glStab 𝔤.𝒟 σ.𝒮.c σ.z₀ t σ.gc).Good (floorSec 𝔣.𝒜 (𝔤.𝒢.smooth t) 𝒪'.hasOrbitEnds (le_refl 2) 0),
            Stab.read h' (Orientation.sgn m (mapOr 𝔣.𝒜 (𝔤.𝒢.smooth t) (le_refl 2) hU' hn hn')) = Stab.read hS (stackMatchOr (cstsOr 𝔫.loops_eq 𝔫.zero_notMem)
              (extOr (𝔨.ext true) (mapOr 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map true) (le_refl 2) (𝔠.orb_uses true) (hl true) (hl' true)) (cstsOr 𝔫.loops_eq 𝔫.zero_notMem))
              (extOr (𝔨.ext false) (mapOr 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map false) (le_refl 2) (𝔠.orb_uses false) (hl false) (hl' false)) (cstsOr 𝔫.loops_eq 𝔫.zero_notMem))) := by
  let _ : Fintype (endSystem δ T.i.X.hB).free.Γ := (endSystem δ T.i.X.hB).free.finite.fintype
  refine (hR σ.𝒮 σ.good σ.caps σ.pts σ.π_eq).1.elim fun s hs => ?_
  have g := hs.2 (Q' := fun t => 𝔤.𝒟.D t) (fun t => Cpt.refl _) (tendsto_const_nhds.congr fun t => ((congrArg norm (sub_self _)).trans norm_zero).symm)
  refine (𝔤.𝒢.eventually_read_letters 𝔠.level 𝔠.uses 𝔠.pairs 𝔫.fitted 𝔫.isMarked (GluedMaps.tendsto_R 𝔤.pos_param) 𝔤.ends 𝔤.al 𝔤.N 𝔤.β 𝔤.isCst 𝔤.T₁ 𝔤.T₂ 𝔤.glueS 𝔤.glueF 𝔤.near (fun t => ⟨𝔤.al_target t, 𝔤.al_symm t⟩) 𝔫.off hs.1 hφ he hl hl' hlu hll 𝔨.form 𝔨.α_eq σ.good).elim fun hS K => ⟨hS, ?_⟩
  filter_upwards [K, g] with t K g
  intro 𝒪' hU' hϑ l' hn hn' hle
  refine g.elim fun g1 g2 => ?_
  refine (K hU' hϑ hn hn' hle (Cpt.refl _) g1 g2).elim fun m hm => ⟨m, hm.1, fun h' => ?_⟩
  have := hm.2 h'
  rwa [tr_self] at this

end SFT

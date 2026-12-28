import SFT.Orientation.GermSetup
import SFT.Orientation.GermInputsTransfer

/-!
# The sign rule at a face from the inputs at the own germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`HasOwnInputs` is the statement `BlockInputs` for the own germ of one system `𝔰` of compatible charts at the joined building (`GermSetup.own`), with the linear form `ρ' = -r` of the charts and the isomorphisms of the floors which belong to this germ. **`HasOwnInputs.hasFloorInputs`**, **`HasOwnInputs.isGluedFloors`**: the inputs at all floor germs of floors without nodes, and the sign rule at a face, follow. `HasOwnInputs` is a hypothesis of these theorems.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface Building EndSystem ChartData SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} (hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

/-- **The inputs at the own germ.** For two floors without nodes and without trivial cylinders, a matching `M` and decorations `d`, `d'` which fit, and for every system `𝔰` of compatible charts at the joined building `x`: let `G₀` be the isomorphism of the centre with the building over `x`, `e₁` the image of the decoration of the centre, and `f_v`, `f_u` the isomorphisms which belong to the own germ and to `G₀ ∘ Φ`. Then the inputs `BlockInputs` hold for the own germ, with the form `-r` of the charts, for all operators in `Lin(∂̄_J̃, x)`, `Lin(∂̄_J̃, x_b)` which are related along the own germ. -/
def HasOwnInputs : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0), v.IsSmoothFloor → u.IsSmoothFloor → ∀ (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), Fits M d d' → (∀ z, ¬ v.data.IsTrivialCyl z) → (∀ z, ¬ u.data.IsTrivialCyl z) →
    ∀ {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (𝔰 : GermSetup x 𝔉 hv hu M d d')
      (G₀ : Building.Iso (bld 𝔰.F.T.i.X.hB) (𝔰.F.T.bld (R.S.A.X.PObj.levelVal 1 x))) (e₁ : NumDeco bp (𝔰.F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
      (∀ y, G₀.φ.φ y = ChartData.pr (𝔰.F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 y) → (decoMap bp (𝔰.F.T.pt (R.S.A.X.PObj.levelVal 1 x)).2).Rel 𝔰.𝔠.e₀.num e₁ → e₁.toDeco = 𝔰.𝔠.e₀.map G₀ →
        ∀ (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet)
          (fv : Building.Iso v ((𝔰.F.Tb 𝔰.bv).bld (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bv)))) (fu : Building.Iso u ((𝔰.F.Tb 𝔰.bu).bld (R.S.A.X.PObj.levelVal 1 (𝔰.F.xb 𝔰.bu)))),
          IsFloorIso 𝔰.F.T (𝔰.F.Tb 𝔰.bv) _ _ 0 (VarGermRel (𝔰.own hd hF.2.isScSmooth.1).toVarGerm 𝔰.bv) (inLow (𝔰.𝔠.Φ.trans G₀)) fv → IsFloorIso 𝔰.F.T (𝔰.F.Tb 𝔰.bu) _ _ 1 (VarGermRel (𝔰.own hd hF.2.isScSmooth.1).toVarGerm 𝔰.bu) (inUpp (𝔰.𝔠.Φ.trans G₀)) fu →
            ∀ (honto : (𝔰.own hd hF.2.isScSmooth.1).Onto) (S : ↥((𝔰.own hd hF.2.isScSmooth.1).point hys).T →L[ℝ] ↥((𝔰.own hd hF.2.isScSmooth.1).point hys).K) (hS : S ∈ ((𝔰.own hd hF.2.isScSmooth.1).point hys).linSet R.F)
              (Sb : ∀ b, ↥((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).T →L[ℝ] ↥((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).K) (hSb : ∀ b, Sb b ∈ ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).linSet R.F),
              ((𝔰.own hd hF.2.isScSmooth.1).blockData hys hyb honto (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys) (𝔰.out_spec hd hF.2.isScSmooth.1 hys).1 (𝔰.own_dgb_eq_zero hd hF.2.isScSmooth.1 hys hyb)).Related S (ContinuousLinearMap.piMap Sb) →
                BlockInputs (XX := fun b => ↥((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).T) (WW := fun b => ↥((𝔰.own hd hF.2.isScSmooth.1).pointb hyb b).K)
                  ((𝔰.own hd hF.2.isScSmooth.1).blockData hys hyb honto (𝔰.F.outAt 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hys) (𝔰.out_spec hd hF.2.isScSmooth.1 hys).1 (𝔰.own_dgb_eq_zero hd hF.2.isScSmooth.1 hys hyb)) 𝔰.bu 𝔰.bv
                  (ptOpr hF.2 ((𝔰.own hd hF.2.isScSmooth.1).point hys) hS) (ptOpr hF.2 ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bu) (hSb 𝔰.bu)) (ptOpr hF.2 ((𝔰.own hd hF.2.isScSmooth.1).pointb hyb 𝔰.bv) (hSb 𝔰.bv))
                  (readOr hF.2 hys (decoOrx hd hX hF hft hsec hn hb 𝔰.F.T 𝔰.F.T.mem hys e₁) hS) (readOr hF.2 (hyb 𝔰.bu) (limDeco hd hX hF hft hsec hn hb (𝔰.F.xb 𝔰.bu) (𝔰.F.Tb 𝔰.bu) (d'.map fu) (hyb 𝔰.bu)) (hSb 𝔰.bu))
                  (readOr hF.2 (hyb 𝔰.bv) (limDeco hd hX hF hft hsec hn hb (𝔰.F.xb 𝔰.bv) (𝔰.F.Tb 𝔰.bv) (d.map fv) (hyb 𝔰.bv)) (hSb 𝔰.bv)) (faceSign M d d' 𝔉.orbPar)

set_option maxHeartbeats 3200000 in
/-- **The inputs of the sign rule at all floor germs follow from the inputs at the own germs.** -/
theorem HasOwnInputs.hasFloorInputs (h : HasOwnInputs hd hX hF hft hsec hn hb) : HasFloorInputs 𝔉.orbPar Building.IsSmoothFloor (limDeco hd hX hF hft hsec hn hb) := by
  have := paracompactSpace_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_pullback R.S.A.B
  have hbump := admitsBumpFunctions_rep R
  suffices HI : HasFloorInputsAt 𝔉.orbPar Building.IsSmoothFloor (limDeco hd hX hF hft hsec hn hb) from fun {_ _} => HI.hasFloorInputs
  intro v u hv hu cv cu M d d' hfit x T 𝒥 _ xb Tb Y G 𝔤 bv bu hg hys hyb
  refine Nonempty.elim (hg.nonempty_germSetup cv cu hb hfit hd hF.2.isScSmooth.1 hys) fun 𝔰 => ?_
  refine Exists.elim (𝔰.𝔠.exists_deco (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) T) fun G₀ K => Exists.elim K fun e₁ K => Exists.elim K fun e K => ?_
  refine Exists.elim (hg.exists_isFloorIso ((𝔰.𝔠.Φ.trans G₀).trans (trivIso 𝔰.F.T T))) fun fv L => Exists.elim L fun fu L => ⟨fv, fu, e, K.2.2.2.2.1, K.2.2.2.2.2.1, ?_⟩
  have hg' := 𝔰.own_isFloorGerm hd hF.2.isScSmooth.1 hg.nv hg.nu
  refine Exists.elim (hg'.exists_isFloorIso (𝔰.𝔠.Φ.trans G₀)) fun fv' L' => Exists.elim L' fun fu' L' => ?_
  have hyb' := 𝔰.xb_mem_smoothSet
  intro honto ρ hρ h0 hh hB hc hi S hS Sb hSb hrel
  refine Nonempty.elim (𝔰.nonempty_change hd hF.2.isScSmooth.1 hys (hyb := hyb) (hyb' := hyb') hg hρ hi) fun Δ => ?_
  have honto' := 𝔰.own_onto hd hys hbump hF.2 hg Δ honto
  have key := FaceSetup.germInputsAt_of_own (hd := hd) (hX := hX) (hF := hF) (hft := hft) (hsec := hsec) (hn := hn) (hb := hb) (d := d) (d' := d') (hyb := hyb) 𝔰.G 𝔰.Λ (𝔰.own_toVarGerm hd hF.2.isScSmooth.1) hyb' (e₁ := e₁) 𝔰.γ 𝔰.cylInj 𝔰.vanish 𝔰.cylHol hbump 𝔰.u₀_eq 𝔰.top hg hg' honto' L.1 L.2 L'.1 L'.2 𝔰.center_mem
    (h hv hu cv cu M d d' hfit hg.nv hg.nu hys 𝔰 G₀ e₁ K.1 K.2.1 K.2.2.1 hyb' fv' fu' L'.1 L'.2 honto')
  have key' := key honto ρ hρ h0 hh hB hc hi S hS Sb hSb hrel
  rw [K.2.2.2.2.2.2 hys]
  exact key'

/-- **The sign rule at a face from the inputs at the own germs**, for floors without nodes. -/
theorem HasOwnInputs.isGluedFloors (h : HasOwnInputs hd hX hF hft hsec hn hb) : IsGluedFloors 𝔉.orbPar Building.IsSmoothFloor (limDeco hd hX hF hft hsec hn hb) :=
  isGluedFloors_of_inputs h.hasFloorInputs

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasOwnInputs", "hasFloorInputs", "isGluedFloors"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n

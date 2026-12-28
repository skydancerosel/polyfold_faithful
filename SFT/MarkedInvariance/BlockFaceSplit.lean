import SFT.MarkedInvariance.BlockFaceValues
import SFT.Marked.FaceValue
/-!
# The form of a block splits on the faces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* `sum_altWedge_degrees`: in a sum of products of forms of the floors only the products of the degrees `p`, `q` are different from zero, if the vectors are carried into spaces of these dimensions.
* `CutsOn.eventually_values_upper`, `CutsOn.eventually_values_lower`: at the points of the face near `x` the values with heights are those at the images under the two cut maps.
* **`splitsOnFaces_upper`**, **`splitsOnFaces_lower`**: the form `τ ∧ Ω_w(b)` splits on the faces, for a sphere on the upper or on the lower floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {ι : Type} [Fintype ι] {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {O : Set R.S.A.Obj} {bv bu : 𝒥}

/-! ## 1. The degrees -/

set_option maxHeartbeats 3200000 in
/-- **Only the products of the degrees `p`, `q` occur** if the vectors `β` are carried into spaces of the dimensions `p`, `q`. -/
theorem sum_altWedge_degrees {f₀ f₁ : R.S.A.Obj → R.S.A.Obj} {O' : Set R.S.A.Obj} (hf₀ : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f₀ O') (hf₁ : R.S.A.X.PObj.IsScSmoothOn R.S.A.X.PObj f₁ O') {K : Type} [Fintype K] {D₀ D₁ : K → ℕ} {m p q : ℕ} (e : ∀ s, D₀ s + D₁ s = m) (hpq : p + q = m)
    (c : K → ℝ) (a : ∀ s, EpForm R (D₀ s)) (b : ∀ s, EpForm R (D₁ s)) [Fintype {s // D₀ s = p ∧ D₁ s = q}] (y : R.S.A.X.PObj.Level 1) (hy : R.S.A.X.PObj.levelVal 1 y ∈ O') {y₀ y₁ : R.S.A.X.PObj.Level 1} (h₀ : f₀ (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 y₀) (h₁ : f₁ (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 y₁)
    (β : Fin m → R.S.A.X.PObj.tangentFiber y) (E₀ : Submodule ℝ (R.S.A.X.PObj.tangentFiber y₀)) (E₁ : Submodule ℝ (R.S.A.X.PObj.tangentFiber y₁)) [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] (d₀ : Module.finrank ℝ E₀ = p) (d₁ : Module.finrank ℝ E₁ = q)
    (hβ₀ : ∀ i, tangentMapOnCLM hf₀ hy h₀ (β i) ∈ E₀) (hβ₁ : ∀ i, tangentMapOnCLM hf₁ hy h₁ (β i) ∈ E₁) :
    ∑ s, c s * ((altWedge (pullOn hf₀ (a s).1 y hy) (pullOn hf₁ (b s).1 y hy)).domDomCongr (finCongr (e s))) β =
      ∑ l : {s // D₀ s = p ∧ D₁ s = q}, c l.1 * ((altWedge (pullOn hf₀ (castForm l.2.1 (a l.1)).1 y hy) (pullOn hf₁ (castForm l.2.2 (b l.1)).1 y hy)).domDomCongr (finCongr hpq)) β := by
  classical
  obtain rfl : y₀ = _ := R.S.A.X.PObj.levelVal_injective 1 (h₀.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ (hf₀.mapsTo_levelSet 1 ⟨hy, R.S.A.X.PObj.levelVal_mem y⟩)).symm)
  obtain rfl : y₁ = _ := R.S.A.X.PObj.levelVal_injective 1 (h₁.symm.trans (R.S.A.X.PObj.levelVal_levelMk 1 _ (hf₁.mapsTo_levelSet 1 ⟨hy, R.S.A.X.PObj.levelVal_mem y⟩)).symm)
  have h2 : ∑ s, c s * ((altWedge (pullOn hf₀ (a s).1 y hy) (pullOn hf₁ (b s).1 y hy)).domDomCongr (finCongr (e s))) β =
      ∑ s with D₀ s = p ∧ D₁ s = q, c s * ((altWedge (pullOn hf₀ (a s).1 y hy) (pullOn hf₁ (b s).1 y hy)).domDomCongr (finCongr (e s))) β := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rfl
    · have h1 := e s
      exact mul_eq_zero_of_right _ (altWedge_eq_zero_of_finrank _ _ _ _ E₀ E₁ d₀ d₁ h1 hpq (fun h2 => hs ⟨h2, by omega⟩) β hβ₀ hβ₁)
  refine h2.trans ((Finset.sum_subtype _ (by simp) _).trans (Finset.sum_congr rfl fun l _ => ?_))
  exact congrArg _ (congrArg (fun F : (R.S.A.X.PObj.tangentFiber y) [⋀^Fin m]→ₗ[ℝ] ℝ => F β) (altWedge_castForm hf₀ hf₁ l.2.1 l.2.2 (e l.1) hpq (a l.1) (b l.1) y hy))

/-! ## 2. The values at the points of the face -/

section Values

variable {α : Building H 3 (δ.δ 0).δ} {e : 𝒥 ≃ Fin (α.data.top + 1)} {ρ : ℝ → ℝ}

/-- **The floors of the points of the face near `x`**: such a point is a building `γ` with two floors and with the sphere, the images under the two cut maps are its floors, and the floor `b₀` has the sphere if the floor `b₀` of `α` has it. -/
theorem CutsOn.eventually_floors (hO : CutsOn 𝔤 S α e O) (hS : 𝔤.IsCut S) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hc : α.HasSphere) {b₀ : 𝒥} {i₀ : ℕ} (hi₀ : i₀ ≤ 1) (hb₀ : (e b₀).1 = i₀) (hs : (α.floorBlock (hi₀.trans ht.ge)).HasSphere) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex y = 1 → ∃ (γ : Building H 3 (δ.δ 0).δ) (hγt : γ.data.top = 1), R.g y = buildingClass δ γ ∧ γ.HasSphere ∧ R.g (𝔤.cut S bv y) = buildingClass δ (γ.floorBlock (Nat.zero_le _)) ∧ R.g (𝔤.cut S bu y) = buildingClass δ (γ.floorBlock hγt.ge) ∧ (γ.floorBlock (hi₀.trans hγt.ge)).HasSphere := by
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := (degIndex_eq_top hx).trans ht
  have ho : IsOpen (R.over (hasSphereSet δ)) := R.isOpen_over isClopen_hasSphereSet.2
  have key : ∀ y ∈ O, R.S.A.X.PObj.degIndex y = 1 → ∀ γ : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ γ → ∀ (b : 𝒥) (i : ℕ) (_ : (e b).1 = i) (hi' : i ≤ γ.data.top), R.g (𝔤.cut S b y) = buildingClass δ (γ.floorBlock hi') := by
    rintro y hy hdy γ hγ b _ rfl hi'
    exact hO.floor y hy (hdy.trans hdx.symm) γ hγ b hi'
  have h1 : 𝔤.cut S b₀ (R.S.A.X.PObj.levelVal 1 x) ∈ R.over (hasSphereSet δ) :=
    show R.g _ ∈ hasSphereSet δ from (key _ hO.mem hdx α hx b₀ i₀ hb₀ (hi₀.trans ht.ge)) ▸ mem_hasSphereSet.2 hs
  have h2 : R.S.A.X.PObj.levelVal 1 x ∈ R.over (hasSphereSet δ) := show R.g _ ∈ hasSphereSet δ from hx ▸ mem_hasSphereSet.2 hc
  filter_upwards [hO.isOpen.mem_nhds hO.mem, ho.mem_nhds h2, ((hS.isScSmoothOn_cut b₀).continuousOn.continuousAt ((𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S))).eventually_mem (ho.mem_nhds h1)] with y hy hys hyu hdy
  obtain ⟨Ty⟩ := ChartTriv.nonempty R y
  have hγ := (buildingClass_bld Ty Ty.mem).symm
  have hγt : (Ty.bld y).data.top = 1 := (hO.top_eq y hy (hdy.trans hdx.symm) _ hγ).trans ht
  have k := key y hy hdy _ hγ
  exact ⟨_, hγt, hγ, mem_hasSphereSet.1 (hγ ▸ (show R.g y ∈ hasSphereSet δ from hys)), k bv 0 hbv _, k bu 1 hbu _, mem_hasSphereSet.1 (k b₀ i₀ hb₀ (hi₀.trans hγt.ge) ▸ (show R.g (𝔤.cut S b₀ y) ∈ hasSphereSet δ from hyu))⟩

/-- **At the points of the face near `x` with the sphere on the upper floor** the values are those of the floors. -/
theorem CutsOn.eventually_values_upper (hO : CutsOn 𝔤 S α e O) (hS : 𝔤.IsCut S) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hc : α.HasSphere) (hs : (α.floorBlock ht.ge).HasSphere) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex y = 1 → blockValues ρ R y = blockValues ρ R (𝔤.cut S bu y) + sliceValues R 0 (𝔤.cut S bv y) ∧ sphereValues R y = sphereValues R (𝔤.cut S bu y) := by
  filter_upwards [hO.eventually_floors hS hx ht hc le_rfl hbu hs hbv hbu] with y hy hdy
  obtain ⟨γ, hγt, h1, h2, h3, h4, h5⟩ := hy hdy
  have h6 := Building.blockMultiset_floors_upper (ρ := ρ) hγt h2 h5
  rw [blockValues_eq ρ h1 h2, blockValues_eq ρ h4 h5, sliceValues_eq R h3, sphereValues_eq h1 h2, sphereValues_eq h4 h5, h6.1, h6.2, Multiset.map_add]
  exact ⟨rfl, rfl⟩

/-- **At the points of the face near `x` with the sphere on the lower floor** the values are those of the floors. -/
theorem CutsOn.eventually_values_lower (hO : CutsOn 𝔤 S α e O) (hS : 𝔤.IsCut S) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hc : α.HasSphere) (hs : (α.floorBlock (Nat.zero_le _)).HasSphere) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1) :
    ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex y = 1 → blockValues ρ R y = sliceValues R 1 (𝔤.cut S bu y) + blockValues ρ R (𝔤.cut S bv y) ∧ sphereValues R y = sphereValues R (𝔤.cut S bv y) := by
  filter_upwards [hO.eventually_floors hS hx ht hc zero_le_one hbv hs hbv hbu] with y hy hdy
  obtain ⟨γ, hγt, h1, h2, h3, h4, h5⟩ := hy hdy
  have h6 := Building.blockMultiset_floors_lower (ρ := ρ) hγt h2 h5
  rw [blockValues_eq ρ h1 h2, blockValues_eq ρ h3 h5, sliceValues_eq R h4, sphereValues_eq h1 h2, sphereValues_eq h3 h5, h6.1, h6.2, Multiset.map_add]
  exact ⟨rfl, rfl⟩

end Values

/-! ## 3. The splitting -/

section Splits

variable {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
  (hΘ₁ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i + primD (β i))) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- `τ ∧ Ω_w(b)` as a form on the ep-groupoid of the buildings. -/
abbrev blockEp (w : List τ) : EpForm R (k + wordDeg d w) := ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩

/-- `Ω_w` as a form on the ep-groupoid of the buildings. -/
abbrev wordEp (w : List τ) : EpForm R (wordDeg d w) := ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩

/-- The places with the degrees `p`, `q`, for a sphere on the upper floor. -/
abbrev UpperPlaces (d : τ → ℕ) (k : ℕ) (w : List τ) (p q : ℕ) : Type := {S : Finset (Fin w.length) // k + wordDeg d (Weyl.restrictWord w Sᶜ) = p ∧ wordDeg d (Weyl.restrictWord w S) = q}

/-- The places with the degrees `p`, `q`, for a sphere on the lower floor. -/
abbrev LowerPlaces (d : τ → ℕ) (k : ℕ) (w : List τ) (p q : ℕ) : Type := {S : Finset (Fin w.length) // wordDeg d (Weyl.restrictWord w Sᶜ) = p ∧ k + wordDeg d (Weyl.restrictWord w S) = q}

variable {α : Building H 3 (δ.δ 0).δ}

open Classical in
set_option maxHeartbeats 3200000 in
/-- **The form `τ ∧ Ω_w(b)` splits on the faces with the sphere on the upper floor.** -/
theorem splitsOnFaces_upper (ht : α.data.top = 1) (hc : α.HasSphere) (hs : (α.floorBlock ht.ge).HasSphere) (w : List τ) {p q : ℕ} (hpq : p + q = k + wordDeg d w) :
    SplitsOnFaces R α hpq (blockEp hρ Θ β hΘ hβ η hη w) (fun l : UpperPlaces d k w p q => (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour l.1)) (fun l => castForm l.2.1 (blockEp hρ Θ β hΘ hβ η hη (Weyl.restrictWord w l.1ᶜ))) fun l => castForm l.2.2 (wordEp Θ hΘ (Weyl.restrictWord w l.1)) := by
  intro ι _ x 𝒥 _ T xb 𝔤 S hS e O bv bu hx hO hbv hbu
  obtain ⟨U, hU, oU, mU⟩ := eventually_nhds_iff.1 (hO.eventually_values_upper (ρ := ρ) hS hx ht hc hs hbv hbu)
  filter_upwards [oU.mem_nhds mU] with a ha N l hN hd y hy hyS hyN hred γ hγ yu yv hyu hyv Eu Ev _ _ hEu hEv hβu hβv
  subst hy
  have hT := submanifoldTangent_inter_isOpen (P := R.S.A.X.PObj) (A := N) oU ha
  refine (sphereBlockForm_of_values_upper hρ Θ β hβ η (hS.isScSmoothOn_cut bu) (hS.isScSmoothOn_cut bv) (hN.inter_isOpen oU) y hyS ⟨hyN, ha⟩ (hT ▸ hred) (fun z hz => hU z hz.1.2 (hd z hz.1.1)) γ (hT ▸ hγ)).trans ?_
  exact sum_altWedge_degrees (hS.isScSmoothOn_cut bu) (hS.isScSmoothOn_cut bv) (D₀ := fun S => k + wordDeg d (Weyl.restrictWord w Sᶜ)) (D₁ := fun S => wordDeg d (Weyl.restrictWord w S)) (fun S => (Nat.add_assoc _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))) hpq _
    (fun S => blockEp hρ Θ β hΘ hβ η hη (Weyl.restrictWord w Sᶜ)) (fun S => wordEp Θ hΘ (Weyl.restrictWord w S)) y hyS hyu hyv γ Eu Ev hEu hEv hβu hβv

open Classical in
set_option maxHeartbeats 3200000 in
/-- **The form `τ ∧ Ω_w(b)` splits on the faces with the sphere on the lower floor**; the forms on the upper floor are `Θ_i + dβ_i`. -/
theorem splitsOnFaces_lower (ht : α.data.top = 1) (hc : α.HasSphere) (hs : (α.floorBlock (Nat.zero_le _)).HasSphere) (w : List τ) {p q : ℕ} (hpq : p + q = k + wordDeg d w) :
    SplitsOnFaces R α hpq (blockEp hρ Θ β hΘ hβ η hη w) (fun l : LowerPlaces d k w p q => (-1 : ℝ) ^ (k * wordDeg d (Weyl.restrictWord w l.1ᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour l.1)) (fun l => castForm l.2.1 (wordEp (fun i => Θ i + primD (β i)) hΘ₁ (Weyl.restrictWord w l.1ᶜ)))
      fun l => castForm l.2.2 (blockEp hρ Θ β hΘ hβ η hη (Weyl.restrictWord w l.1)) := by
  intro ι _ x 𝒥 _ T xb 𝔤 S hS e O bv bu hx hO hbv hbu
  obtain ⟨U, hU, oU, mU⟩ := eventually_nhds_iff.1 (hO.eventually_values_lower (ρ := ρ) hS hx ht hc hs hbv hbu)
  filter_upwards [oU.mem_nhds mU] with a ha N l hN hd y hy hyS hyN hred γ hγ yu yv hyu hyv Eu Ev _ _ hEu hEv hβu hβv
  subst hy
  have hT := submanifoldTangent_inter_isOpen (P := R.S.A.X.PObj) (A := N) oU ha
  refine (sphereBlockForm_of_values_lower hρ Θ β hβ η (hS.isScSmoothOn_cut bu) (hS.isScSmoothOn_cut bv) (hN.inter_isOpen oU) y hyS ⟨hyN, ha⟩ (hT ▸ hred) (fun z hz => hU z hz.1.2 (hd z hz.1.1)) γ (hT ▸ hγ)).trans ?_
  exact sum_altWedge_degrees (hS.isScSmoothOn_cut bu) (hS.isScSmoothOn_cut bv) (D₀ := fun S => wordDeg d (Weyl.restrictWord w Sᶜ)) (D₁ := fun S => k + wordDeg d (Weyl.restrictWord w S)) (fun S => (Nat.add_left_comm _ _ _).trans (congrArg (k + ·) (wordDeg_restrictWord_add d w S))) hpq _
    (fun S => wordEp (fun i => Θ i + primD (β i)) hΘ₁ (Weyl.restrictWord w Sᶜ)) (fun S => blockEp hρ Θ β hΘ hβ η hη (Weyl.restrictWord w S)) y hyS hyu hyv γ Eu Ev hEu hEv hβu hβv

end Splits

end SFT

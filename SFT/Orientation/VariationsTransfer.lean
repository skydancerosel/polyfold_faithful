import SFT.Orientation.VariationsFree
import SFT.Orientation.VariationsNeck
import SFT.Building.RestrictPieces

/-!
# The maps and the fields of a glued building on the pieces of the building at the face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `y` be a building with one floor and without nodes, isomorphic to the member `Ψ'(p₀')` of a chart `X'` centred at a building with several floors.

* **`exists_glBack`**: the derivative of the local inverse of the projection to a glued surface, off the discs.
* **`CentreSetup.map_glPoint`**: if the maps of `p₀'` off the discs are those of the centre, then the maps of `y` off the discs are those of the centre, up to a shift on every floor.
* `CentreSetup.glFld`: the field on the pieces of `X'` which comes from a field on `y`; **`CentreSetup.exists_deriv_glPoint`**: the derivatives of the maps of `y` are those of the maps at the centre of `X'`, composed with an isomorphism which takes a field `Y` to `glFld Y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The local inverse of the projection to the glued surface -/

section Back

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O) {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M}

/-- A point off the closed discs is in the domain of the gluing. -/
theorem offDisc_mem_dom {p : α.X.S} (hp : ∀ x, p ∉ F.𝒟.cdisk x 1) : p ∈ (frozenBase (short_exponential F) o₀).𝒟.dom (frozenBase (short_exponential F) o₀).c₀ :=
  Free.mem_dom (B := frozenBase (short_exponential F) o₀) fun x _ hx => hp x (disk_subset_cdisk _ _ (inner_cdisk_subset (l := twoScale) x hx))

/-- The projection to the glued surface, off the discs. -/
theorem frozen_q_proj {p : α.X.S} (hp : ∀ x, p ∉ F.𝒟.cdisk x 1) : (frozenBase (short_exponential F) o₀).q p = F.𝒟.proj (F.c .exponential o₀) p :=
  ofIso_q (short_exponential F o₀) (F.agreesOn o₀) (NodalSurface.Iso.refl _) (offDisc_mem_dom o₀ hp)

/-- **The derivative of the local inverse** of `r ∘ q`, where `q` is the projection to the glued surface and `r` a holomorphic open embedding of the glued surface: it transfers the fields, it is complex linear, and it gives the derivatives of functions. -/
theorem exists_glBack (h0 : o₀.1.2 = 0) (r : HolEmb (F.surf .exponential o₀).X.j k) {p : α.X.S} (hp : ∀ x, p ∉ F.𝒟.cdisk x 1) :
    ∃ T : E2 →L[ℝ] E2, Bijective T ∧ (∀ v, T (k.J (r.f ((frozenBase (short_exponential F) o₀).q p)) v) = α.X.j.J p (T v)) ∧
      (∀ Y : M → E2, pullF (frozenBase (short_exponential F) o₀) (r.pullV Y) p = T (Y (r.f ((frozenBase (short_exponential F) o₀).q p)))) ∧
      ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : M → G) (g : α.X.S → G), MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, G) g p → (∀ᶠ p' in 𝓝 p, f (r.f ((frozenBase (short_exponential F) o₀).q p')) = g p') →
        ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) f (r.f ((frozenBase (short_exponential F) o₀).q p)) : E2 →L[ℝ] G) v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) g p : E2 →L[ℝ] G) (T v) := by
  set B := frozenBase (short_exponential F) o₀ with hB
  have hd : p ∈ B.𝒟.dom B.c₀ := offDisc_mem_dom o₀ hp
  have hk : B.k₀ = α.X.j := by
    change F.𝔡.j o₀.1.2 = _
    rw [h0, F.𝔡.j_zero]
  let R : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hd) (B.q p)
  have hsec : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (B.sec hd) (B.q p) R := ((contMDiffAt_sec hd).mdifferentiableAt (by simp)).hasMFDerivAt
  have hR : ∀ v, R ((F.surf .exponential o₀).X.j.J (B.q p) v) = α.X.j.J p (R v) := by
    obtain ⟨R', b1, b2⟩ := intertwines_sec_base hd
    obtain rfl : R' = R := hasMFDerivAt_unique b1 hsec
    intro v
    rw [b2, sec_q, hk]
  let T : E2 →L[ℝ] E2 := R ∘L tf r.g (r.f (B.q p))
  have hgT : ContinuousAt r.g (r.f (B.q p)) := (r.smooth_g (B.q p)).continuousAt
  have hq := (contMDiffAt_q hd).mdifferentiableAt (by simp)
  have hRinj : Injective R := by
    -- `q ∘ sec = id`
    have h1 : (fun y => B.q (B.sec hd y)) =ᶠ[𝓝 (B.q p)] id := eventually_q_sec hd
    have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => B.q (B.sec hd y)) (B.q p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.q (B.sec hd (B.q p)) : E2 →L[ℝ] E2).comp R) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (B.q p) (g := B.q) (f := B.sec hd) (by rw [sec_q]; exact hq.hasMFDerivAt) hsec
    have h3 := hasMFDerivAt_unique (h2.congr_of_eventuallyEq h1.symm) (hasMFDerivAt_id (B.q p))
    exact LeftInverse.injective (g := (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) B.q (B.sec hd (B.q p)) : E2 →L[ℝ] E2)) fun v => congrArg (fun S : E2 →L[ℝ] E2 => S v) h3
  have hTinj : Injective T := hRinj.comp (LeftInverse.injective (g := tf r.f (B.q p)) fun v => r.tf_tg (B.q p) v)
  refine ⟨T, ⟨hTinj, (LinearMap.injective_iff_surjective (f := (T : E2 →ₗ[ℝ] E2))).1 hTinj⟩, fun v => ?_, fun Y => ?_, fun {G} _ _ f g hg h v => ?_⟩
  · change R (tf r.g (r.f (B.q p)) (k.J (r.f (B.q p)) v)) = _
    rw [r.holo_g, hR]; rfl
  · rw [pullF_of_mem _ hd]; rfl
  · have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, G) (fun m => g (B.sec hd (r.g m))) (r.f (B.q p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) g p : E2 →L[ℝ] G).comp T) := by
      have b1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun m => B.sec hd (r.g m)) (r.f (B.q p)) T :=
        HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (r.f (B.q p)) (g := B.sec hd) (f := r.g) (by rw [r.left]; exact hsec) ((r.smooth_g (B.q p)).mdifferentiableAt (by simp)).hasMFDerivAt
      refine HasMFDerivAt.comp (I' := 𝓘(ℝ, E2)) (r.f (B.q p)) (g := g) (f := fun m => B.sec hd (r.g m)) ?_ b1
      rw [r.left, sec_q]; exact hg.hasMFDerivAt
    have a2 : f =ᶠ[𝓝 (r.f (B.q p))] fun m => g (B.sec hd (r.g m)) := by
      rw [ContinuousAt, r.left] at hgT
      have hs := (contMDiffAt_sec hd).continuousAt
      rw [ContinuousAt, sec_q hd] at hs
      filter_upwards [r.right (B.q p), hgT.eventually (eventually_q_sec hd), (hs.comp hgT).eventually h] with m h1 h2 h3
      change f (r.f (B.q (B.sec hd (r.g m)))) = g (B.sec hd (r.g m)) at h3
      rw [← h3, h2, h1]
    exact congrArg (fun S : E2 →L[ℝ] G => S v) (a1.congr_of_eventuallyEq a2).mfderiv

end Back

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)



namespace CentreSetup

/-! ## 2. The maps at the points off the discs -/

omit [T2Space Q] [FiniteDimensional ℝ E] in
/-- The neighbourhoods in a disjoint union of surfaces. -/
theorem nhds_pieceMk {I : Type} [Finite I] {Y : I → NodalSurface 0} (c : I) (p : (Y c).S) : 𝓝 (⟨c, p⟩ : (NodedSurface.sigma Y).S) = map (fun p => (⟨c, p⟩ : (NodedSurface.sigma Y).S)) (𝓝 p) := Sigma.nhds_mk (σ := fun c => (Y c).S) c p

/-- Near a point off the discs all points are off the discs. -/
theorem _root_.SFT.ChartData.eventually_offDiscs {x : (NodedSurface.sigma X'.Y).S} (hx : Perturbation.Change.OffDiscs X' x) (hxp : x ∉ X'.B.punct) : ∀ᶠ x' in 𝓝 x, Perturbation.Change.OffDiscs X' x' ∧ x' ∉ X'.B.punct := by
  obtain ⟨c, p⟩ := x
  refine Eventually.and ?_ (X'.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hxp)
  refine (congrArg (Filter.Eventually _) (nhds_pieceMk c p)).mpr (eventually_map.2 ?_)
  exact (X'.𝓕.S.G c).𝒟.isClosed_union.isOpen_compl.mem_nhds hx

/-- **The maps of `y` at the points off the discs**, if the maps of `p₀'` off the discs are those of the centre of `X'`: they are the maps of the building at the centre of `X'`, up to a shift on every floor. -/
theorem map_glPoint (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) {x : (NodedSurface.sigma X'.Y).S} (hx : Perturbation.Change.OffDiscs X' x) (hxp : x ∉ X'.B.punct) :
    S.T.i.X.B.a (S.glPoint C x) = X'.B.a x + (gluedShift p₀'.1.1 (flo X'.hB x) + C.M.lev X'.lam S.T.i.X.center 0) ∧ S.T.i.X.B.u (S.glPoint C x) = X'.B.u x := by
  have := S.top; have := S.node; have := S.iface
  let p : S.Corr C := S.corrOf C hx hxp
  have hp : p.1.2 ∉ S.T.i.X.B.punct := fun h => Corr.notMem_pts S C p ((mem_pts_iff S.T.i.X.hB).2 (Or.inl h))
  have e0 : uOf p₀' x = (X'.B.a x, X'.L.emb (X'.B.u x)) := by
    rw [hv x hx hxp]; exact X'.h₀.1 _ hxp
  constructor
  · have h1 := (C.eventually_value S.T.i.X.nodalPts_eq_empty hr S.top_eq p.2.1 p.2.2.1 p.2.2.2).self_of_nhds S.T.i.X.center_mem
    rw [C.f_center, C.parAt_center, sub_self, (C.tendsto_bkB S.T.i.X.nodalPts_eq_empty p.1.2).1] at h1
    have h2 : (uOf p₀' x).1 + gluedShift p₀'.1.1 (flo X'.hB x) = (uOf S.T.i.X.center p.1.2).1 - C.M.lev X'.lam S.T.i.X.center 0 := congrArg Prod.fst h1
    have h3 : (uOf S.T.i.X.center p.1.2).1 = S.T.i.X.B.a p.1.2 := congrArg Prod.fst (S.T.i.X.h₀.1 _ hp)
    rw [h3, e0] at h2
    change S.T.i.X.B.a p.1.2 = _
    linarith
  · have h1 := S.uOf_corr C hr p
    rw [show uOf p₀' p.1.1 = _ from e0] at h1
    exact (X'.L.embedding.injective h1).symm

/-- The piece `c'` of the glued surface as a part of `y`. -/
def glEmb (c' : X'.I) : HolEmb (X'.glPieces p₀' c').j S.T.i.X.Srf.j := HolEmb.comp (isoHol C.glIso.symm) (HolEmb.mkSigma (X'.glPieces p₀') c')

theorem glEmb_q {x : (NodedSurface.sigma X'.Y).S} (hx : Perturbation.Change.OffDiscs X' x) :
    (S.glEmb C x.1).f ((frozenBase (short_exponential (X'.𝓕.T.F x.1)) (X'.𝓕.parO p₀' x.1)).q x.2) = S.glPoint C x := by
  rw [frozen_q_proj (F := X'.𝓕.T.F x.1) (X'.𝓕.parO p₀' x.1) (p := x.2) fun z hz => hx (mem_union.2 ⟨z, hz⟩)]
  rfl

/-- **The field on the pieces of `X'` which comes from the field `Y` on `y`.** -/
def glFld (Y : S.T.i.X.Srf.S → E2) (x : (NodedSurface.sigma X'.Y).S) : E2 := pullF (frozenBase (short_exponential (X'.𝓕.T.F x.1)) (X'.𝓕.parO p₀' x.1)) ((S.glEmb C x.1).pullV Y) x.2

/-- The deformation parameters of the member. -/
theorem _root_.SFT.ChartData.parO_snd_eq_zero (hp' : p₀' ∈ X'.O) (h0 : p₀'.2 = 0) (c' : X'.I) : (X'.𝓕.parO p₀' c').1.2 = 0 := by
  rw [show (X'.𝓕.parO p₀' c').1 = X'.𝓕.famPar p₀' c' from optO_val _ ((X'.goodAt hp').param c')]
  exact congrFun h0 c'

/-- **The derivatives of the maps of `y`** at a point off the discs: there is an isomorphism `T` of the tangent spaces which takes the fields on `y` to the fields on the pieces of `X'`, and the derivatives of the maps of `y` are those of the maps at the centre of `X'`, composed with `T`. -/
theorem exists_deriv_glPoint (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) {x : (NodedSurface.sigma X'.Y).S} (hx : Perturbation.Change.OffDiscs X' x) (hxp : x ∉ X'.B.punct) :
    ∃ T : E2 →L[ℝ] E2, Bijective T ∧ (∀ Y : S.T.i.X.Srf.S → E2, T ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J (S.glPoint C x) (Y (S.glPoint C x))) = (1 / 2 : ℝ) • (NodedSurface.sigma X'.Y).j.J x (S.glFld C Y x)) ∧
      (∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) S.T.i.X.B.a (S.glPoint C x) : E2 →L[ℝ] ℝ) v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X'.B.a x : E2 →L[ℝ] ℝ) (T v)) ∧
      ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : Q → G), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ h →
        ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) (fun y => h (S.T.i.X.B.u y)) (S.glPoint C x) : E2 →L[ℝ] G) v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, G) (fun y => h (X'.B.u y)) x : E2 →L[ℝ] G) (T v) := by
  obtain ⟨c', p⟩ := x
  have hpp : ∀ z, p ∉ (X'.𝓕.T.F c').𝒟.cdisk z 1 := fun z hz => hx (mem_union.2 ⟨z, hz⟩)
  obtain ⟨T, hTb, hT1, hT2, hT3⟩ := exists_glBack (F := X'.𝓕.T.F c') (X'.𝓕.parO p₀' c') (ChartData.parO_snd_eq_zero hp' h0 c') (S.glEmb C c') hpp
  rw [show (S.glEmb C c').f ((frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')).q p) = S.glPoint C ⟨c', p⟩ from S.glEmb_q C hx] at hT1 hT2 hT3
  have hs := h'.smooth ⟨c', p⟩ (fun h => by
    rcases (mem_pts_iff X'.hB).1 h with h | h
    · exact hxp h
    · exact hx (mem_union.2 ⟨⟨p, mem_nodalPts_sigma.1 h⟩, SmallDiskStructure.self_mem_cdisk _ zero_le_one⟩))
  have hm : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p' : (X'.Y c').S => (⟨c', p'⟩ : (NodedSurface.sigma X'.Y).S)) p (ContinuousLinearMap.id ℝ E2) := by
    have h1 := ((HolEmb.mkSigma X'.Y c').smooth.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p' : (X'.Y c').S => (⟨c', p'⟩ : (NodedSurface.sigma X'.Y).S)) p) (mfderiv_sigmaMk (M := fun c => (X'.Y c).S) c' p)).mp h1
  refine ⟨T, hTb, fun Y => ?_, ?_⟩
  · rw [map_smul, hT1, ← hT2]; rfl
  have hnear : ∀ᶠ p' in 𝓝 p, (Perturbation.Change.OffDiscs X' ⟨c', p'⟩ ∧ (⟨c', p'⟩ : (NodedSurface.sigma X'.Y).S) ∉ X'.B.punct) ∧ flo X'.hB ⟨c', p'⟩ = flo X'.hB ⟨c', p⟩ := by
    have h1 := (ChartData.eventually_offDiscs hx hxp).and (flo_near (hB := X'.hB) ⟨c', p⟩)
    exact eventually_map.1 ((congrArg (Filter.Eventually _) (nhds_pieceMk c' p)).mp h1)
  constructor
  · have ha := (hs.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hm
    let k : ℝ := gluedShift p₀'.1.1 (flo X'.hB ⟨c', p⟩) + C.M.lev X'.lam S.T.i.X.center 0
    have hg : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun p' : (X'.Y c').S => X'.B.a ⟨c', p'⟩ + k) p (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X'.B.a ⟨c', p⟩ : E2 →L[ℝ] ℝ) :=
      ((hasFDerivAt_id (X'.B.a ⟨c', p⟩)).add_const k).hasMFDerivAt.comp p ha
    refine fun v => (hT3 S.T.i.X.B.a _ hg.mdifferentiableAt ?_ v).trans ?_
    · filter_upwards [hnear] with p' hp1
      rw [S.glEmb_q C hp1.1.1, (S.map_glPoint C hr hv hp1.1.1 hp1.1.2).1, hp1.2]
    · exact congrArg (fun S : E2 →L[ℝ] ℝ => S (T v)) hg.mfderiv
  · intro G _ _ h hh v
    have hu := (((hh _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) (hs.2.mdifferentiableAt (by simp)).hasMFDerivAt)
    have hg := hu.comp p hm
    refine (hT3 (fun y => h (S.T.i.X.B.u y)) _ hg.mdifferentiableAt ?_ v).trans ?_
    · filter_upwards [hnear] with p' hp1
      rw [S.glEmb_q C hp1.1.1, (S.map_glPoint C hr hv hp1.1.1 hp1.1.2).2]; rfl
    · exact (congrArg (fun S : E2 →L[ℝ] G => S (T v)) hg.mfderiv).trans (congrArg (fun S : E2 →L[ℝ] G => S (T v)) hu.mfderiv).symm

end CentreSetup

end All

end SFT

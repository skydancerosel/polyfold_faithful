import SFT.Orientation.LimitOrientation
import SFT.Orientation.CentreDeco
import SFT.Hamiltonian.SignsOfOrientations

/-!
# The orientations of `∂̄_J̃` at all smooth objects

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 15.1–15.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorem 6.6.17 and Definition 12.5.4.

`centreOrx` is the orientation at a smooth object whose building has one floor and no nodes, for a decoration of the building. Here it is extended to all smooth objects by the limit `limOrx`.

* `CentreNatural`: the morphisms carry `centreOrx` to `centreOrx`. **`CentreContinuous`**: `z ↦ centreOrx(z, T_z d)` is continuous near each point. Both are hypotheses here.
* `floorOrx`: `centreOrx` as a function on all smooth objects. `isFloorOrientation_floorOrx`: with the two hypotheses it satisfies `IsFloorOrientation`.
* **`decoOrx`**: the orientation at every smooth object `x`, for a decoration of the building over `x` in a trivialization `T`.
  * `decoOrx_eq_centreOrx`: at a building with one floor and no nodes it is `centreOrx`.
  * `decoOrx_act`: a morphism `φ : x → x'` carries it to the one for the image of the decoration, in all trivializations over `x`, `x'`. `decoOrx_triv`: the change of the trivialization, the case `φ = 1`.
  * `decoOrx_eq_of_transport`: it is found by the transport along one path from `x` to one object with one floor and no nodes; the decorations at the two ends are images of one decoration at the centre of the chart.
  * `decoOrx_numbering`: it does not depend on the numbering of the marked points.
* **`limDeco`**: the resulting `DecoOrientation`, for decorations without a numbering of the marked points. `limDeco_eq_decoOrx`, `limDeco_map`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
  (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)

/-! ## 1. The numbering of the marked points -/

section Numbering

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α β : Building H k δ₀}

/-- The decoration `d` with the numbering of the marked points of `d'`. -/
def _root_.SFT.Building.NumDeco.withM (d d' : NumDeco bp α) : NumDeco bp α := { d.toDeco with M := d'.M, nodupM := d'.nodupM, memM := d'.memM }

theorem _root_.SFT.Building.DecoMap.Rel.withM {F : DecoMap bp α β} {d d' : NumDeco bp α} {f f' : NumDeco bp β} (h : F.Rel d f) (h' : F.Rel d' f') : F.Rel (d.withM d') (f.withM f') := ⟨h.1, h.2.1, h'.2.2.1, h.2.2.2⟩

theorem _root_.SFT.Building.NumDeco.eq_withM {d d' : NumDeco bp α} (h : d'.toDeco = d.toDeco) : d' = d.withM d' := by
  obtain ⟨D, M, h1, h2⟩ := d
  obtain ⟨D', M', h1', h2'⟩ := d'
  obtain rfl : D' = D := h
  rfl

/-- **A numbering of the marked points** for a decoration without one. -/
def _root_.SFT.Building.Deco.num (d : Deco bp α) : NumDeco bp α :=
  { d with M := α.isBuilding.finite_mark.toFinset.toList, nodupM := Finset.nodup_toList _, memM := fun x => by rw [Finset.mem_toList, Set.Finite.mem_toFinset] }

/-- The image under an isomorphism, with the image of the numbering. -/
theorem exists_mapNum {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (e : NumDeco bp α) :
    ∃ e' : NumDeco bp β, e'.toDeco = e.toDeco.map f ∧ DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f e.cls = e'.cls := by
  obtain ⟨e₁, h1⟩ := (DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f).exists_rel e
  refine ⟨{ e.toDeco.map f with M := e₁.M, nodupM := e₁.nodupM, memM := e₁.memM }, rfl, (DecoClass.mapIso_mk_iff _ _ _ f).2 ⟨rfl, rfl, h1.2.2.1, fun x _ => ⟨1, one_pos, ?_⟩⟩⟩
  rw [one_smul]
  change f.φ.D (f.φ.φ.symm (f.φ.φ x)) (e.ray (f.φ.φ.symm (f.φ.φ x))) = f.φ.D x (e.ray x)
  rw [f.φ.φ.symm_apply_apply]

end Numbering

/-! ## 2. The conditions for `centreOrx` -/

/-- **`z ↦ centreOrx(z, T_z d)` is continuous near each smooth `y`** whose building has one floor and no nodes, for a trivialization `T` near `y`. -/
def CentreContinuous : Prop :=
  ∀ y ∈ floorSet a, y ∈ a.S.A.X.PObj.smoothSet → ∀ d : ModelDeco a bp y, ∃ (x₀ : a.S.A.Obj) (T : ChartTriv a x₀) (hy : y ∈ T.V) (N : Set a.S.A.Obj) (hN : N ⊆ T.V)
    (o' : ∀ z (hz : z ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 z hz), y ∈ N ∧ (∀ z (hz : z ∈ N) (hG : z ∈ floorSet a) (hs : z ∈ a.S.A.X.PObj.smoothSet), o' z hs = centreOrx hd hF hsec hs hn hb hG (ModelDeco.loc T hy d (hN hz))) ∧
    (orLocalTransportLoc hX hft).IsContOn N fun z hz => orxLocEquiv hft hsec z hz (o' z hz)

open Classical in
/-- `centreOrx` at the objects whose building has one floor and no nodes; the other values play no role. -/
def floorOrx (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp y) : Orx a.F hF.2 y hy :=
  if h : y ∈ floorSet a then centreOrx hd hF hsec hy hn hb h d else (orxLocEquiv hft hsec y hy).symm (exists_two_orxLoc hft hy).choose

variable {hd hX hF hft hsec hn hb}

theorem floorOrx_eq {y : a.S.A.Obj} (hy : y ∈ a.S.A.X.PObj.smoothSet) (h : y ∈ floorSet a) (d : ModelDeco a bp y) : floorOrx hd hF hft hsec hn hb y hy d = centreOrx hd hF hsec hy hn hb h d := dif_pos h

/-- The two hypotheses give the conditions over the set of the objects with one floor and no nodes. -/
theorem isFloorOrientation_floorOrx (hN : CentreNatural bp 𝔉 hd hF hsec) (hC : CentreContinuous hd hX hF hft hsec hn hb) : IsFloorOrientation hX hF hft hsec (floorOrx hd hF hft hsec hn hb) where
  act φ h hs hs' d := by
    have h' := (floorSet_iff_of_mor φ rfl rfl).1 h
    rw [floorOrx_eq hs h, floorOrx_eq hs' h']
    exact centreOrx_act hN hn hb h h' rfl rfl d
  cont y h hy d := by
    obtain ⟨x₀, T, hyT, N, hNT, o', h1, h2, h3⟩ := hC y h hy d
    exact ⟨x₀, T, hyT, N, hNT, o', h1, fun z hz hG hs => (h2 z hz hG hs).trans (floorOrx_eq hs hG _).symm, h3⟩

/-- The transport in the chart of `T` of the class of `e` is the class of `ep`, if both are images of one decoration at the centre. -/
theorem loc_symm_cls {x₀ x p : a.S.A.Obj} {T : ChartTriv a x₀} (hx : x ∈ T.V) (hp : p ∈ T.V) {e₀ : NumDeco bp (bld T.i.X.hB)} {e : NumDeco bp (T.bld x)} {ep : NumDeco bp (T.bld p)}
    (he : (decoMap bp (T.pt x).2).Rel e₀ e) (hep : (decoMap bp (T.pt p).2).Rel e₀ ep) : ModelDeco.loc T hx ((ModelDeco.inTriv T hx).symm e.cls) hp = (ModelDeco.inTriv T hp).symm ep.cls := by
  have h1 : transport bp (T.pt x).2 e₀.cls = e.cls := (DecoMap.map_mk_iff _).2 he
  have h2 : transport bp (T.pt p).2 e₀.cls = ep.cls := (DecoMap.map_mk_iff _).2 hep
  rw [ModelDeco.loc, Equiv.apply_symm_apply, ← h1, ← h2]
  exact congrArg _ (congrArg (transport bp (T.pt p).2) ((transport bp (T.pt x).2).symm_apply_apply _))

/-! ## 3. The orientation at every smooth object -/

variable (hd hX hF hft hsec hn hb) in
/-- **The orientation at the smooth object `x`** for the decoration `e` of the building over `x` in the trivialization `T`. -/
def decoOrx {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀) (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (e : NumDeco bp (T.bld x)) : Orx a.F hF.2 x hxs :=
  limOrx hX hF hft hsec (floorOrx hd hF hft hsec hn hb) x hxs ((ModelDeco.inTriv T hx).symm e.cls)

variable (hN : CentreNatural bp 𝔉 hd hF hsec) (hC : CentreContinuous hd hX hF hft hsec hn hb) {x₀ x₀' x x' : a.S.A.Obj} {T : ChartTriv a x₀} {T' : ChartTriv a x₀'}

include hN hC

/-- **At a building with one floor and no nodes it is `centreOrx`.** -/
theorem decoOrx_eq_centreOrx (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (h : x ∈ floorSet a) (e : NumDeco bp (T.bld x)) :
    decoOrx hd hX hF hft hsec hn hb T hx hxs e = centreOrx hd hF hsec hxs hn hb h ((ModelDeco.inTriv T hx).symm e.cls) :=
  ((isFloorOrientation_floorOrx hN hC).limOrx_eq h hxs _).trans (floorOrx_eq hxs h _)

/-- **The morphisms**: if the isomorphism of `φ : x → x'` carries `e` to `e'`, then `φ_*` carries the orientation for `e` to the one for `e'`. -/
theorem decoOrx_act (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = x') (hx : x ∈ T.V) (hx' : x' ∈ T'.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hxs' : x' ∈ a.S.A.X.PObj.smoothSet)
    {e : NumDeco bp (T.bld x)} {e' : NumDeco bp (T'.bld x')} (he : ChartTriv.decoIso (T := T) (T' := T') bp φ h1 h2 hx hx' e.cls = e'.cls) :
    a.S.A.E.orMor hF hsec φ h1 h2 hxs hxs' (decoOrx hd hX hF hft hsec hn hb T hx hxs e) = decoOrx hd hX hF hft hsec hn hb T' hx' hxs' e' := by
  refine ((isFloorOrientation_floorOrx hN hC).limOrx_act φ h1 h2 hxs hxs' _).trans ?_
  have h3 := ModelDeco.inTriv_act (bp := bp) h1 h2 T T' hx hx' ((ModelDeco.inTriv T hx).symm e.cls)
  rw [Equiv.apply_symm_apply, he] at h3
  rw [decoOrx, ← h3, Equiv.symm_apply_apply]

/-- **The change of the trivialization** over the same object. -/
theorem decoOrx_triv (hx : x ∈ T.V) (hx' : x ∈ T'.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {e : NumDeco bp (T.bld x)} {e' : NumDeco bp (T'.bld x)}
    (he : ChartTriv.decoIso (T := T) (T' := T') bp (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) hx hx' e.cls = e'.cls) : decoOrx hd hX hF hft hsec hn hb T hx hxs e = decoOrx hd hX hF hft hsec hn hb T' hx' hxs e' := by
  have h1 := decoOrx_act hN hC (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) hx hx' hxs hxs he
  rwa [a.S.A.E.orMor_unit hF hsec rfl _ _ hxs] at h1

/-- **The value from one path**: `e` at `x` and `e_p` at `p` are images of one decoration `e₀` of the building at the centre of the chart, the building at `p` has one floor and no nodes, and the transport of `c` along one sc-smooth
path in `T.V` from `x` to `p` is `centreOrx` for `e_p`. Then `c` is the orientation at `x`. -/
theorem decoOrx_eq_of_transport (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {p : a.S.A.Obj} (hpT : p ∈ T.V) (hps : p ∈ a.S.A.X.PObj.smoothSet) (hp : p ∈ floorSet a) {e₀ : NumDeco bp (bld T.i.X.hB)}
    {e : NumDeco bp (T.bld x)} {ep : NumDeco bp (T.bld p)} (he : (decoMap bp (T.pt x).2).Rel e₀ e) (hep : (decoMap bp (T.pt p).2).Rel e₀ ep) {γ : (Fin 1 → ℝ) → a.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p) {c : Orx a.F hF.2 x hxs}
    (hc : (orLocalTransportLoc hX hft).transport γ hγ h₀ h₁ hxs hps (orxLocEquiv hft hsec x hxs c) = orxLocEquiv hft hsec p hps (centreOrx hd hF hsec hps hn hb hp ((ModelDeco.inTriv T hpT).symm ep.cls))) :
    c = decoOrx hd hX hF hft hsec hn hb T hx hxs e := by
  refine (isFloorOrientation_floorOrx hN hC).eq_limOrx_of_transport T hx _ hγ hγT h₀ h₁ hxs hps hp hpT (hc.trans (congrArg _ ?_))
  rw [floorOrx_eq hps hp, loc_symm_cls hx hpT he hep]

/-- **The numbering of the marked points plays no role.** -/
theorem decoOrx_numbering (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {e e' : NumDeco bp (T.bld x)} (h : e'.toDeco = e.toDeco) : decoOrx hd hX hF hft hsec hn hb T hx hxs e' = decoOrx hd hX hF hft hsec hn hb T hx hxs e := by
  obtain ⟨e₀, r⟩ := (decoMap bp (T.pt x).2).exists_rel' e
  obtain ⟨e₁, r₁⟩ := (decoMap bp (T.pt x).2).exists_rel' e'
  have r' : (decoMap bp (T.pt x).2).Rel (e₀.withM e₁) e' := NumDeco.eq_withM h ▸ r.withM r₁
  refine (isFloorOrientation_floorOrx hN hC).limOrx_congr T hx hxs (Eventually.of_forall fun y hG hy hyT => ?_)
  obtain ⟨f, s⟩ := (decoMap bp (T.pt y).2).exists_rel e₀
  obtain ⟨f₁, s₁⟩ := (decoMap bp (T.pt y).2).exists_rel e₁
  rw [loc_symm_cls hx hyT r s, loc_symm_cls hx hyT r' (s.withM s₁), floorOrx_eq hy hG, floorOrx_eq hy hG]
  have h1 := centreOrx_renumber (hx := hy) hN hn hb hG T hyT (e := f) (e' := f.withM f₁) (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) rfl
  have h2 : f.toDeco.ends.Nodup := List.nodup_append.2 ⟨f.nodupP, f.nodupN, fun x h1 y h2 e => by
    subst e; exact disjoint_left.1 (T.bld _).isBuilding.neg_pos ((f.memN x).1 h2) ((f.memP x).1 h1)⟩
  rw [show (f.withM f₁).toDeco.ends = f.toDeco.ends from rfl, Weyl.koszulExp_self _ h2] at h1
  exact h1.eq

omit hN hC

/-! ## 4. The orientation as a `DecoOrientation` -/

section Deco

variable {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}

variable (hd hX hF hft hsec hn hb) in
/-- **The orientation of `∂̄_J̃` at every smooth object, for every decoration of the building.** -/
def limDeco : DecoOrientation hF bp := fun _ T d hys => decoOrx hd hX hF hft hsec hn hb T T.mem hys d.num

variable (hN' : CentreNatural bp 𝔉 hd hF hsec) (hC' : CentreContinuous hd hX hF hft hsec hn hb) {x x' : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x'))
include hN' hC'

/-- It is `decoOrx` for every numbering of the marked points; so the statements for `decoOrx` hold for `limDeco`. -/
theorem limDeco_eq_decoOrx (e : NumDeco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    limDeco hd hX hF hft hsec hn hb x T e.toDeco hys = decoOrx hd hX hF hft hsec hn hb T T.mem hys e := decoOrx_numbering hN' hC' T.mem hys rfl

/-- **The morphisms carry it to the one for the image of the decoration.** The case `φ = 1` is the change of the trivialization. -/
theorem limDeco_map (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x') (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)))
    (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) :
    R.S.A.E.orMor hF hsec φ h1 h2 hys hys' (limDeco hd hX hF hft hsec hn hb x T d hys) = limDeco hd hX hF hft hsec hn hb x' T' (d.map (ChartTriv.morIso (T := T) (T' := T') φ h1 h2 T.mem T'.mem)) hys' := by
  obtain ⟨e', h3, h4⟩ := exists_mapNum (ChartTriv.morIso (T := T) (T' := T') φ h1 h2 T.mem T'.mem) d.num
  refine (decoOrx_act hN' hC' φ h1 h2 T.mem T'.mem hys hys' h4).trans ((limDeco_eq_decoOrx hN' hC' T' e' hys').symm.trans ?_)
  rw [h3]; rfl

end Deco

end SFT

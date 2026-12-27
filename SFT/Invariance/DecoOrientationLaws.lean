import SFT.Orientation.LimitDeco

/-!
# The laws of the orientations with values in the decorations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1 and Sections 15.1–15.5.

* **`ChartTriv.exists_morIso_eq`**: every isomorphism of the buildings over two objects belongs to a morphism between the objects.
* `Building.RayTurn.push`, `OrSgn.eq_iff`; `IsFloorOrientation.limOrx_ne`: if the orientations for two decorations are different at the objects with one floor and no nodes near `x`, their limits at `x` are different.
* **`decoOrx_turn`**: the sign rule for a change of the decoration (order of the punctures, rotation of the markers) holds at every smooth object, not only at the buildings with one floor and no nodes.
* **`IsLawful o`**: the three laws of a choice of orientations `o(x, T, d)`: the morphisms carry `o(d)` to `o(d')` if they carry `d` to `d'`; another order of the punctures gives the Koszul sign; the rotation of one marker by `1/κ` changes the orientation if and only if the orbit is bad.
* **`isLawful_limDeco`**: `limDeco` has these laws. No index and no connectedness of the building occurs, and marked points are allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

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

/-! ## 1. Every isomorphism belongs to a morphism -/

/-- **Every isomorphism of the buildings over `y` and `y'` belongs to a morphism `y → y'`.** There is a form `e` on which `f` differs from all other isomorphisms, since they are finitely many; the vectors with the forms `e` and `f_* e` lie over the same point of `|W|`. -/
theorem ChartTriv.exists_morIso_eq {x₀ x₀' y y' : a.S.A.Obj} {T : ChartTriv a x₀} {T' : ChartTriv a x₀'} (hy : y ∈ T.V) (hy' : y' ∈ T'.V) (f : (T.bld y).Iso (T'.bld y')) :
    ∃ (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = y) (h2 : a.S.A.X.tgt φ = y'), ChartTriv.morIso (T := T) (T' := T') φ h1 h2 hy hy' = f := by
  classical
  have hfin : Finite ((T.bld y).Iso (T'.bld y')) := Building.finite_iso le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt _ _
  let p : {g : (T.bld y).Iso (T'.bld y') // g ≠ f} → Submodule ℝ ((T.bld y).mu δ 0) := fun g => LinearMap.eqLocus (g.1.act 0).toLinearMap (f.act 0).toLinearMap
  obtain ⟨e, he⟩ : ∃ e : (T.bld y).mu δ 0, ∀ g : (T.bld y).Iso (T'.bld y'), g.act 0 e = f.act 0 e → g = f := by
    by_contra h
    push Not at h
    have hcov : ⋃ g, (p g : Set ((T.bld y).mu δ 0)) = univ := eq_univ_of_forall fun e => by
      obtain ⟨g, h1, h2⟩ := h e
      exact mem_iUnion.2 ⟨⟨g, h2⟩, h1⟩
    obtain ⟨g, hg⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    refine g.2 (Building.Iso.eq_of_act fun e => ?_)
    have h4 : e ∈ p g := hg ▸ Submodule.mem_top
    exact h4
  obtain ⟨w, hw⟩ := ChartTriv.exists_form_eq hy e
  obtain ⟨w', hw'⟩ := ChartTriv.exists_form_eq hy' (f.act 0 e)
  have h1 : a.S.Γ (a.S.A.E.toEpGroupoid.π w.1) = a.S.Γ (a.S.A.E.toEpGroupoid.π w'.1) := by
    rw [ChartTriv.π_form hy w, ChartTriv.π_form hy' w', hw, hw']
    exact Building.π_pair_act f _ _ e
  obtain ⟨⟨⟨φ, w₁⟩, h⟩, h2, h3⟩ := (GroupoidStr.π_eq_π_iff _).1 (a.S.Γ.injective h1)
  change w₁ = w.1 at h2
  subst h2
  have h4 : a.S.A.E.μ ⟨(φ, w.1), h⟩ = w'.1 := h3
  have h5 : a.S.A.X.src φ = y := (show a.S.A.P w.1 = a.S.A.X.src φ from h).symm.trans w.2
  have h6 : a.S.A.X.tgt φ = y' := (a.S.A.E.P_μ ⟨(φ, w.1), h⟩).symm.trans ((congrArg a.S.A.P h4).trans w'.2)
  refine ⟨φ, h5, h6, he _ ?_⟩
  have h7 := ChartTriv.isMorIso_morIso (T := T) (T' := T') (h1 := h5) (h2 := h6) (hy := hy) (hy' := hy') w.1 h w.2 ((congrArg a.S.A.P h4).trans w'.2)
  rw [show (⟨w.1, w.2⟩ : a.S.A.P ⁻¹' {y}) = w from rfl, hw] at h7
  rw [h7, ← hw']
  exact congrArg _ (Subtype.ext h4)

/-! ## 2. The change of the decoration at every smooth object -/

namespace Building

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α β : Building H k δ₀}

/-- **The rotations of the markers are carried by a map of decorations**, with the same sign. -/
theorem RayTurn.push {par : orbits H → ZMod 2} {F : DecoMap bp α β} (hF : F.IsRot) {j : α.dom.S → ℕ} {e e' : NumDeco bp α} {f f' : NumDeco bp β} (h : F.Rel e f) (h' : F.Rel e' f') (t : RayTurn α j e.ray e'.ray) :
    ∃ j' : β.dom.S → ℕ, RayTurn β j' f.ray f'.ray ∧ decoSign par β j' f.toDeco.ends f'.toDeco.ends = decoSign par α j e.toDeco.ends e'.toDeco.ends := by
  classical
  let j' : β.dom.S → ℕ := fun y => if h : ∃ x, α.IsFree x ∧ F.f x = y then j h.choose else 0
  have hj : ∀ x, α.IsFree x → j' (F.f x) = j x := fun x hx => by
    have h1 : ∃ z, α.IsFree z ∧ F.f z = F.f x := ⟨x, hx, rfl⟩
    change (if h : ∃ z, α.IsFree z ∧ F.f z = F.f x then j h.choose else 0) = _
    rw [dif_pos h1, F.injFree h1.choose_spec.1 hx h1.choose_spec.2]
  refine ⟨j', fun y hy P hP => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := F.exists_isFree hy
    obtain ⟨r, hr, e1⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e2⟩ := h'.2.2.2 x hx
    obtain ⟨s, hs, e3⟩ := t x hx P ((F.orbit x hx).symm.trans hP)
    refine ⟨r' * s * r⁻¹, mul_pos (mul_pos hr' hs) (inv_pos.2 hr), ?_⟩
    rw [e2, e3, e1, map_smul, hF x hx, rot_smul, hj x hx, smul_smul, smul_smul, inv_mul_cancel_right₀ hr.ne']
  · rw [h.decoSign h' j']
    unfold Building.decoSign
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun x hx => ?_))
    beta_reduce
    rw [hj x ((List.mem_append.1 hx).elim (fun h1 => Or.inl ((e'.memP x).1 h1)) fun h1 => Or.inr ((e'.memN x).1 h1))]

end Building

section Sign

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P} [ParacompactSpace (pullbackSpace P X.src)] {f : Obj → W} {x : Obj}

/-- Two orientations which differ by `(-1)^ε` are equal if and only if `ε = 0`. -/
theorem OrSgn.eq_iff {q : ChartPoint B x} {hf : B.IsScFredholmSection f} (hx : x ∈ X.PObj.smoothSet) (hsec : B.HasScPlusSectionsThrough) {ε : ZMod 2} {r r' : q.Or f hf} (h : OrSgn ε r r') : r' = r ↔ ε = 0 := by
  refine ⟨fun e => ?_, fun e => OrSgn.eq (e ▸ h)⟩
  by_contra h1
  obtain ⟨L, hL⟩ := q.linSet_nonempty hf hx hsec
  have h2 := h L hL
  obtain rfl : ε = 1 := (by decide : ∀ ε : ZMod 2, ¬ ε = 0 → ε = 1) ε h1
  rw [e] at h2
  exact sgn_one_ne _ ((sgZ_cast 1 _).symm.trans ((congrArg (fun z => sgZ z _) Nat.cast_one).trans h2.symm))

end Sign

variable {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}

/-- **Two decorations with different `o°` near `x`** have different limits at `x`: the two sections are continuous, so they agree near `x` if they agree at `x`. -/
theorem IsFloorOrientation.limOrx_ne {o : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), ModelDeco a bp y → Orx a.F hF.2 y hy} (ho : IsFloorOrientation hX hF hft hsec o) {x₀ x : a.S.A.Obj} (T : ChartTriv a x₀) (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {d d' : ModelDeco a bp x}
    (h : ∀ᶠ y in 𝓝 x, y ∈ floorSet a → ∀ (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V), o y hy (ModelDeco.loc T hx d hyT) ≠ o y hy (ModelDeco.loc T hx d' hyT)) :
    limOrx hX hF hft hsec o x hxs d ≠ limOrx hX hF hft hsec o x hxs d' := fun he => by
  have hl := ho.isLimitOn_limOrx T hx d
  have hl' := ho.isLimitOn_limOrx T hx d'
  obtain ⟨A, hA, hAo, hxA⟩ := _root_.mem_nhds_iff.1 h
  obtain ⟨W, hW, hxW, hWN, hj⟩ := a.S.A.X.PObj.exists_nhds_scJoinedIn hl.cont.1 hx
  obtain ⟨V, -, -, hVW, ⟨p, hp, hps⟩, -⟩ := traceJoined_floorSet x (W ∩ A) (hW.inter hAo) ⟨hxW, hxA⟩
  obtain ⟨γ, hγ, h₀, h₁, hγN⟩ := hj x hxW p (hVW hp.1).1 hxs hps
  have hpT := hWN (hVW hp.1).1
  have h1 := hl.cont.2 γ hγ (fun t _ => hγN _) h₀ h₁ hxs hps
  have h2 := hl'.cont.2 γ hγ (fun t _ => hγN _) h₀ h₁ hxs hps
  rw [triSec_of_mem _ hx, ModelDeco.loc_self] at h1 h2
  rw [he, h2, hl.eq_on p ⟨hpT, hp.2⟩ hps, hl'.eq_on p ⟨hpT, hp.2⟩ hps, triSec_of_mem _ hpT, triSec_of_mem _ hpT] at h1
  exact hA (hVW hp.1).2 hp.2 hps hpT ((orxLocEquiv hft hsec p hps).injective h1).symm

section Turn

variable {hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃} {hn : 2 ≤ n} {hb : 𝔉.IsBased bp} (hC : CentreContinuous hd hX hF hft hsec hn hb)

include hC in
/-- **The sign for a change of the decoration, at every smooth object.** `e`, `e'` are decorations of the building over `x` in the trivialization `T`, which differ by the order of the punctures and by rotations of the markers by `j_z / κ_z`. The two orientations are equal if and only if the exponent of the sign is `0`. -/
theorem decoOrx_turn {x₀ x : a.S.A.Obj} {T : ChartTriv a x₀} (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {e e' : NumDeco bp (T.bld x)} {j : (T.bld x).dom.S → ℕ} (hj : RayTurn (T.bld x) j e.ray e'.ray) :
    decoOrx hd hX hF hft hsec hn hb T hx hxs e' = decoOrx hd hX hF hft hsec hn hb T hx hxs e ↔ decoSign 𝔉.orbPar (T.bld x) j e.toDeco.ends e'.toDeco.ends = 0 := by
  have ho := isFloorOrientation_floorOrx hC
  obtain ⟨e₀, r⟩ := (decoMap bp (T.pt x).2).exists_rel' e
  obtain ⟨e₀', r'⟩ := (decoMap bp (T.pt x).2).exists_rel' e'
  have h0 := RayTurn.pull (isRot_decoMap (T.pt x).2) r r' hj
  have h1 := DecoMap.Rel.decoSign (par := 𝔉.orbPar) r r' j
  have key : ∀ (y : a.S.A.Obj) (hG : y ∈ floorSet a) (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V),
      floorOrx hd hF hft hsec hn hb y hy (ModelDeco.loc T hx ((ModelDeco.inTriv T hx).symm e'.cls) hyT) = floorOrx hd hF hft hsec hn hb y hy (ModelDeco.loc T hx ((ModelDeco.inTriv T hx).symm e.cls) hyT) ↔
        decoSign 𝔉.orbPar (T.bld x) j e.toDeco.ends e'.toDeco.ends = 0 := fun y hG hy hyT => by
    obtain ⟨f, s⟩ := (decoMap bp (T.pt y).2).exists_rel e₀
    obtain ⟨f', s'⟩ := (decoMap bp (T.pt y).2).exists_rel e₀'
    obtain ⟨j', h2, h3⟩ := RayTurn.push (par := 𝔉.orbPar) (isRot_decoMap (T.pt y).2) s s' h0
    rw [loc_symm_cls hx hyT r s, loc_symm_cls hx hyT r' s', floorOrx_eq hy hG, floorOrx_eq hy hG, h1, ← h3]
    exact (centreOrx_turn (hd := hd) (hF := hF) (hsec := hsec) (hx := hy) hn hb hG T hyT (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) h2).eq_iff hy hsec
  by_cases hs : decoSign 𝔉.orbPar (T.bld x) j e.toDeco.ends e'.toDeco.ends = 0
  · exact iff_of_true (ho.limOrx_congr T hx hxs (Eventually.of_forall fun y hG hy hyT => (key y hG hy hyT).2 hs)) hs
  · exact iff_of_false (ho.limOrx_ne T hx hxs (Eventually.of_forall fun y hG hy hyT => mt (key y hG hy hyT).1 hs)) hs

end Turn

/-! ## 3. The laws -/

section Laws

variable {R : CRRep δ} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- **The laws of a choice of orientations** `o(x, T, d)`, for the parities `par` of the orbits:
* `act`: if the isomorphism of the morphism `φ : x → x'` carries the decoration `d` to `d'`, then `φ_* o(d) = o(d')`;
* `renumber`: for another order of the ends, with the same markers, the orientation is the same if and only if the exponent of the Koszul sign is `0`;
* `rotate`: if the marker at one end is rotated by `1/κ`, the orientation is the same if and only if the orbit is good. -/
structure IsLawful (hsec : R.S.A.B.HasScPlusSectionsThrough) (par : orbits H → ZMod 2) (o : DecoOrientation hF bp) : Prop where
  act : ∀ {x x' : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x')
    (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x'))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet),
      Deco.Along (ChartTriv.morIso (T := T) (T' := T') φ h1 h2 T.mem T'.mem) d d' → R.S.A.E.orMor hF hsec φ h1 h2 hys hys' (o x T d hys) = o x' T' d' hys'
  renumber : ∀ {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet),
    d.ray = d'.ray → (o x T d' hys = o x T d hys ↔ Weyl.koszulExp (Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x))) d.ends d'.ends = 0)
  rotate : ∀ {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (z : (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.S) (P : orbits H),
    d.N = d'.N → d.P = d'.P → z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.pos ∨ z ∈ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.neg → (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit z = some P → (∀ y, y ≠ z → d'.ray y = d.ray y) →
      d'.ray z = (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.rot z (1 / P.1.k) (d.ray z) → (o x T d' hys = o x T d hys ↔ ¬ IsBad H P.1)

variable {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}

/-- **The orientation `limDeco` has the three laws**, for the parities of the orbits in the frames `𝔉`. -/
theorem isLawful_limDeco (hC : CentreContinuous hd hX hF hft hsec hn hb) : IsLawful hsec 𝔉.orbPar (limDeco hd hX hF hft hsec hn hb) where
  act {x x'} T T' φ h1 h2 d d' hys hys' h := by
    set f := ChartTriv.morIso (T := T) (T' := T') φ h1 h2 T.mem T'.mem
    -- the numbering of the marked points of the image
    obtain ⟨e', h3, h4⟩ := exists_mapNum f d.num
    let e₁ : NumDeco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x')) := { d' with M := e'.M, nodupM := e'.nodupM, memM := e'.memM }
    have h5 : DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f d.num.cls = e₁.cls := by
      have h6 := (DecoClass.mapIso_mk_iff _ _ _ f).1 h4
      exact (DecoClass.mapIso_mk_iff _ _ _ f).2 ⟨h.N, h.P, h6.2.2.1, fun z hz => h.ray z hz⟩
    exact (decoOrx_act hC φ h1 h2 T.mem T'.mem hys hys' h5).trans (limDeco_eq_decoOrx hC T' e₁ hys').symm
  renumber {x} T d d' hys h := by
    have h1 : RayTurn (T.bld (R.S.A.X.PObj.levelVal 1 x)) (fun _ => 0) d.num.ray d'.num.ray := by
      change RayTurn _ _ d.ray d'.ray
      rw [h]
      exact rayTurn_zero _ _
    refine (decoOrx_turn hC T.mem hys h1).trans ?_
    rw [decoSign_zero]
    exact Iff.rfl
  rotate {x} T d d' hys z P hN' hP' hz hP h0 h1 := by
    classical
    have hj : RayTurn (T.bld (R.S.A.X.PObj.levelVal 1 x)) (fun y => if y = z then 1 else 0) d.num.ray d'.num.ray := fun y _ P' hP' => by
      refine ⟨1, one_pos, ?_⟩
      by_cases h : y = z
      · subst h
        obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
        beta_reduce
        rw [if_pos rfl, one_smul, Nat.cast_one]; exact h1
      · beta_reduce
        rw [if_neg h, one_smul, Nat.cast_zero, zero_div, rot_zero]; exact h0 y h
    refine (decoOrx_turn hC T.mem hys hj).trans ?_
    have hL : d'.num.toDeco.ends = d.num.toDeco.ends := by
      change d'.P ++ d'.N = d.P ++ d.N
      rw [hN', hP']
    have hnd : d.num.toDeco.ends.Nodup := List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x h1 y h2 e => by
      subst e; exact disjoint_left.1 (T.bld _).isBuilding.neg_pos ((d.memN x).1 h2) ((d.memP x).1 h1)⟩
    have hze : z ∈ d.num.toDeco.ends := List.mem_append.2 (hz.imp (d.memP z).2 (d.memN z).2)
    rw [hL, decoSign_single hnd hze, hP]
    change (if IsBad H P.1 then (1 : ZMod 2) else 0) = 0 ↔ _
    by_cases hbad : IsBad H P.1
    · rw [if_pos hbad]; exact iff_of_false (by decide) (not_not.2 hbad)
    · rw [if_neg hbad]; exact iff_of_true rfl hbad

end Laws

end SFT

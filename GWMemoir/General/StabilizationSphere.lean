import GWMemoir.General.GhostSphere
import GWMemoir.General.BubbleTreeSphere
import GWMemoir.P1Mob

/-!
# A spherical component with two special points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Section 2.1 and the discussion before Lemma 2.17.  Let `Z` be a component of a noded Riemann
surface `X` which is a sphere and carries at most two special points `x` and `p`, where `x` is a nodal
point whose partner `y` lies on another component.  Removing `Z`, and letting `y` take the role of `p`,
one obtains a noded surface `X'`, and `X` is `X'` with a sphere attached at `y`.

## Main results

* `exists_clopenPart`: an open and closed part of a noded surface, with prescribed marked points and nodal
  pairs, is a noded surface.
* `exists_holAut_three`: the automorphisms of the sphere are transitive on the triples of distinct points.
* `exists_spherePar_three`: a parametrization of a spherical component with prescribed values at `∞, 0, 1`.
* **`exists_attachIso_of_sphere`**: the surface `X` is isomorphic to `attach X' y'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X Y : NodalSurface m}

/-! ## 1. Open and closed parts -/

/-- A nonempty open and closed set which contains with a nodal point also its partner is the whole surface. -/
lemma eq_univ_of_isClopen_saturated {U : Set X.S} (hU : IsClopen U) (hne : U.Nonempty)
    (hs : ∀ a b, s(a, b) ∈ X.nodes → a ∈ U → b ∈ U) : U = univ := by
  set R : X.S → X.S → Prop := fun a b => s(a, b) ∈ X.nodes with hR
  have hc : ConnectedSpace (Quot R) := X.connected
  have hresp : ∀ a b, R a b → (a ∈ U) = (b ∈ U) := fun a b h =>
    propext ⟨hs a b h, hs b a (by rw [Sym2.eq_swap]; exact h)⟩
  set V : Set (Quot R) := {z | Quot.lift (fun a => a ∈ U) hresp z}
  have hq : Topology.IsQuotientMap (Quot.mk R) := isQuotientMap_quot_mk
  have hV : IsClopen V := ⟨hq.isClosed_preimage.1 hU.1, hq.isOpen_preimage.1 hU.2⟩
  obtain ⟨a, ha⟩ := hne
  have h1 := hV.eq_univ ⟨Quot.mk R a, ha⟩
  refine eq_univ_of_forall fun b => ?_
  have : Quot.mk R b ∈ V := by rw [h1]; trivial
  exact this

/-- The gluing relation which removes the complement of an open and closed set and identifies nothing. -/
def clopenRel {W : Set X.S} (hW : IsClopen W) (hne : W.Nonempty) : GluingRel E2 X.S where
  dom := W
  isOpen_dom := hW.2
  nonempty_dom := hne
  rel _ _ := False
  mem_dom h := h.elim
  symm h := h
  irrefl _ h := h
  unique h _ := h.elim
  closed _ _ _ _ h := h.exists.choose_spec
  deck h := h.elim

section Part

variable {W : Set X.S}

private lemma clopen_rep_proj (hW : IsClopen W) (hne : W.Nonempty) {p : X.S} (hp : p ∈ W) :
    (clopenRel hW hne).rep ((clopenRel hW hne).proj p) = p :=
  ((GluingRel.proj_eq_iff (G := clopenRel hW hne) (GluingRel.rep_mem _) hp).1
    (GluingRel.proj_rep _)).resolve_right id

/-- **An open and closed part of a noded surface**, with prescribed marked points and nodal pairs. -/
theorem exists_clopenPart (hW : IsClopen W) (hne : W.Nonempty) (M : Fin m → X.S) (hM : Injective M) (hMW : ∀ i, M i ∈ W)
    (N : Set (Sym2 X.S)) (hN : N.Finite) (hNW : ∀ e ∈ N, ∀ a ∈ e, a ∈ W) (hNd : ∀ e ∈ N, ¬ e.IsDiag)
    (hNN : ∀ e ∈ N, ∀ e' ∈ N, ∀ a, a ∈ e → a ∈ e' → e = e') (hMN : ∀ i, ∀ e ∈ N, M i ∉ e)
    (hcon : ∀ U ⊆ W, IsClopen U → U.Nonempty → (∀ a b, s(a, b) ∈ N → a ∈ U → b ∈ U) → U = W) :
    ∃ (Y : NodalSurface m) (ι : Y.S → X.S), Injective ι ∧ range ι = W ∧ (∀ y, HolMapAt Y X ι y) ∧
      (∀ i, ι (Y.marked i) = M i) ∧ Sym2.map ι '' Y.nodes = N := by
  classical
  set G := clopenRel hW hne with hG
  have hpr : ∀ {p}, p ∈ W → G.rep (G.proj p) = p := fun hp => clopen_rep_proj hW hne hp
  have hk : G.Invariant X.j := fun _ _ h => h.elim
  have hcpt : CompactSpace G.Space :=
    GluingRel.compactSpace_of (G := G) (K := W) hW.1.isCompact subset_rfl fun p hp => ⟨p, hp, rfl⟩
  have hinj : Injective G.rep := fun a b h => by rw [← GluingRel.proj_rep a, h, GluingRel.proj_rep]
  have hrange : range G.rep = W :=
    Subset.antisymm (by rintro _ ⟨a, rfl⟩; exact GluingRel.rep_mem a) fun p hp => ⟨_, hpr hp⟩
  have hsm : ∀ a, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G.rep a := fun a => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep a
    exact GluingRel.contMDiffAt_lift (G := G) (n := ⊤) (f := id) (fun p q h => (h : False).elim) hp contMDiffAt_id
  have hcont : Continuous G.rep := continuous_iff_continuousAt.2 fun a => (hsm a).continuousAt
  set N' : Set (Sym2 G.Space) := Sym2.map G.rep ⁻¹' N with hN'
  have hmap : Injective (Sym2.map G.rep) := Sym2.map.injective hinj
  have hsurj : Sym2.map G.rep '' N' = N := by
    refine Subset.antisymm (image_preimage_subset _ _) fun e he => ?_
    induction e with
    | h a b =>
      have ha := hNW _ he a (Sym2.mem_mk_left _ _)
      have hb := hNW _ he b (Sym2.mem_mk_right _ _)
      have e1 : Sym2.map G.rep s(G.proj a, G.proj b) = s(a, b) := by
        rw [Sym2.map_mk, hpr ha, hpr hb]
      exact ⟨s(G.proj a, G.proj b), by rw [hN', mem_preimage, e1]; exact he, e1⟩
  let Y : NodalSurface m :=
    { S := G.Space
      j := GluingRel.descend X.j hk
      marked := ⟨fun i => G.proj (M i), fun i i' h => hM (by
        have := congrArg G.rep h
        rwa [hpr (hMW i), hpr (hMW i')] at this)⟩
      nodes := N'
      finite_nodes := hN.preimage hmap.injOn
      not_diag := fun e he h => hNd _ he ((Sym2.isDiag_map hinj).2 h)
      disjoint := fun e he e' he' a ha ha' => hmap (hNN _ he _ he' (G.rep a)
        (Sym2.mem_map.2 ⟨a, ha, rfl⟩) (Sym2.mem_map.2 ⟨a, ha', rfl⟩))
      marked_not_nodal := fun i e he h => hMN i _ he (Sym2.mem_map.2 ⟨_, h, hpr (hMW i)⟩)
      connected := by
        set R : G.Space → G.Space → Prop := fun a b => s(a, b) ∈ N' with hR
        have hπ : Continuous (Quot.mk R) := continuous_quot_mk
        have hpre : PreconnectedSpace (Quot R) := preconnectedSpace_iff_clopen.2 fun V hV => by
          rcases V.eq_empty_or_nonempty with h | ⟨v, hv⟩
          · exact Or.inl h
          right
          induction v using Quot.ind with
          | mk a =>
            set U : Set X.S := G.rep '' (Quot.mk R ⁻¹' V) with hU
            have hUW : U ⊆ W := by rintro _ ⟨b, -, rfl⟩; exact GluingRel.rep_mem b
            have hUc : IsClopen U := by
              have h1 : IsClopen (Quot.mk R ⁻¹' V) := hV.preimage hπ
              refine ⟨(h1.1.isCompact.image hcont).isClosed, ?_⟩
              have h2 : U = G.dom ∩ G.proj ⁻¹' (Quot.mk R ⁻¹' V) := by
                ext p
                constructor
                · rintro ⟨b, hb, rfl⟩
                  exact ⟨GluingRel.rep_mem b, by rw [mem_preimage, GluingRel.proj_rep]; exact hb⟩
                · rintro ⟨hp, hb⟩; exact ⟨_, hb, hpr hp⟩
              rw [h2]
              exact GluingRel.isOpen_iff.1 h1.2
            have h3 := hcon U hUW hUc ⟨_, a, hv, rfl⟩ (by
              rintro _ q hpq ⟨b, hb, rfl⟩
              have hq := hNW _ hpq q (Sym2.mem_mk_right _ _)
              refine ⟨G.proj q, ?_, hpr hq⟩
              have h4 : R b (G.proj q) := by
                change Sym2.map G.rep s(b, G.proj q) ∈ N
                rw [Sym2.map_mk, hpr hq]; exact hpq
              change Quot.mk R (G.proj q) ∈ V
              rw [← Quot.sound h4]; exact hb)
            refine eq_univ_of_forall fun z => ?_
            induction z using Quot.ind with
            | mk b =>
              have : G.rep b ∈ U := by rw [h3]; exact GluingRel.rep_mem b
              obtain ⟨b', hb', h5⟩ := this
              rw [← hinj h5]; exact hb'
        exact { toPreconnectedSpace := hpre, toNonempty := ⟨Quot.mk R (G.proj hne.some)⟩ } }
  refine ⟨Y, G.rep, hinj, hrange, fun a => ?_, fun i => hpr (hMW i), hsurj⟩
  refine holMapAt_of_hasMFDerivAt (X := Y) hcont.continuousAt (Eventually.of_forall fun b => ?_)
  refine ⟨_, ((hsm b).mdifferentiableAt (by simp)).hasMFDerivAt, fun v => ?_⟩
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep b
  obtain ⟨w, rfl⟩ := (GluingRel.mfderiv_proj_bijective hp).2 v
  have h1 : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.rep (G.proj p) : E2 →L[ℝ] E2) (G.dproj p w) = w := fun w => by
    have h2 := mfderiv_comp p ((hsm (G.proj p)).mdifferentiableAt (by simp)) (GluingRel.mdifferentiableAt_proj hp)
    have h3 : (G.rep ∘ G.proj) =ᶠ[𝓝 p] id := by
      filter_upwards [hW.2.mem_nhds hp] with q hq using hpr hq
    rw [h3.mfderiv_eq, mfderiv_id] at h2
    exact (congrArg (fun L => L w) h2).symm
  have h2 : (GluingRel.descend X.j hk).J (G.proj p) (G.dproj p w) = G.dproj p (X.j.J p w) :=
    GluingRel.descend_proj hk hp w
  change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.rep (G.proj p) : E2 →L[ℝ] E2)
    ((GluingRel.descend X.j hk).J (G.proj p) (G.dproj p w)) =
    X.j.J (G.rep (G.proj p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.rep (G.proj p) : E2 →L[ℝ] E2) (G.dproj p w))
  rw [h2, h1, h1, hpr hp]

end Part

/-! ## 2. Parametrizations of a sphere with prescribed values -/

/-- **The automorphisms of the sphere are transitive on the triples of distinct points.** -/
theorem exists_holAut_three {a b : Fin 3 → S2} (ha : Injective a) (hb : Injective b) :
    ∃ Φ : HolAutS2, ∀ i, Φ.φ (a i) = b i := by
  have key : ∀ a : Fin 3 → S2, Injective a → ∃ p : p1Conf3, ∀ i, p1Pt p i = a i := fun a ha =>
    ⟨⟨(a 0, a 1, a 2), ha.ne (by decide), ha.ne (by decide), ha.ne (by decide)⟩, fun i => by
      fin_cases i <;> rfl⟩
  obtain ⟨p, hp⟩ := key a ha
  obtain ⟨q, hq⟩ := key b hb
  refine ⟨p1MAutComp (p1MobAut p).symm (p1MobAut q), fun i => ?_⟩
  change p1Mob q (p1MobInv p (a i)) = b i
  rw [← hp, p1MobInv_eval, p1Mob_eval, hq]

/-- The points `∞, 0, 1` of the sphere. -/
def spherePts : Fin 3 → S2 := ![inftyS, zeroS, zetaS.symm 1]

lemma spherePts_injective : Injective spherePts := by
  have h1 : inftyS ≠ zetaS.symm 1 := fun h =>
    mem_zetaS_source.1 (zetaS.map_target (mem_univ (1 : ℂ))) h.symm
  have h2 : zeroS ≠ zetaS.symm 1 := fun h => by
    have := congrArg zetaS h
    rw [zetaS_zeroS, zetaS_symm_apply] at this
    exact zero_ne_one this
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first
    | exact zeroS_ne_inftyS h | exact zeroS_ne_inftyS h.symm | exact h1 h | exact h1 h.symm
    | exact h2 h | exact h2 h.symm)

/-- A parametrization of a component composed with an automorphism of the sphere. -/
theorem spherePar_comp_aut {x : X.S} {g : S2 → X.S} (hg : P1soPar X x g) (Φ : HolAutS2) :
    P1soPar X x (g ∘ Φ.φ) := by
  have hd : ∀ y v, p1soDg X (g ∘ Φ.φ) y v =
      p1soDg X g (Φ.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y : E2 →L[ℝ] E2) v) := fun y v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp y ((hg.smooth _).mdifferentiableAt (by simp))
      ((Φ.smooth_φ y).mdifferentiableAt (by simp)))
  have hs : Surjective Φ.φ := fun y => ⟨Φ.ψ y, Φ.right y⟩
  refine ⟨hg.smooth.comp Φ.smooth_φ, hg.inj.comp fun a b h => ?_, ?_, fun y => ?_, fun y v => ?_⟩
  · rw [← Φ.left a, h, Φ.left]
  · rw [hs.range_comp, hg.range_eq]
  · have h1 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y : E2 →L[ℝ] E2) := fun v w h => by
      have h2 := mfderiv_comp y ((Φ.smooth_ψ _).mdifferentiableAt (by simp))
        ((Φ.smooth_φ y).mdifferentiableAt (by simp))
      have h3 : Φ.ψ ∘ Φ.φ = id := funext Φ.left
      rw [h3, mfderiv_id] at h2
      have h4 : ∀ v : E2, v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.ψ (Φ.φ y) : E2 →L[ℝ] E2)
          ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ.φ y : E2 →L[ℝ] E2) v) := fun v =>
        congrArg (fun T : E2 →L[ℝ] E2 => T v) h2
      rw [h4 v, h4 w, h]
    intro v w h
    rw [hd, hd] at h
    exact h1 (hg.dinj _ h)
  · rw [hd, hd]
    refine Eq.trans ?_ (hg.holo _ _)
    exact congrArg _ (Φ.holo y v).symm

/-- **A parametrization of a spherical component with prescribed values** at `∞, 0, 1`. -/
theorem exists_spherePar_three {x : X.S} {g : S2 → X.S} (hg : P1soPar X x g) {b : Fin 3 → X.S}
    (hb : Injective b) (hbx : ∀ i, b i ∈ connectedComponent x) :
    ∃ g', P1soPar X x g' ∧ ∀ i, g' (spherePts i) = b i := by
  have h1 : ∀ i, ∃ q, g q = b i := fun i => by have := hbx i; rwa [← hg.range_eq] at this
  choose a ha using h1
  have hai : Injective a := fun i j h => hb (by rw [← ha i, h, ha j])
  obtain ⟨Φ, hΦ⟩ := exists_holAut_three spherePts_injective hai
  exact ⟨g ∘ Φ.φ, spherePar_comp_aut hg Φ, fun i => by rw [comp_apply, hΦ, ha]⟩

/-- The same for the points `∞` and `0`. -/
theorem exists_spherePar_two {x a b : X.S} {g : S2 → X.S} (hg : P1soPar X x g) (hab : a ≠ b)
    (ha : a ∈ connectedComponent x) (hb : b ∈ connectedComponent x) :
    ∃ g', P1soPar X x g' ∧ g' inftyS = a ∧ g' zeroS = b := by
  obtain ⟨c, hc, h1, h2⟩ : ∃ c ∈ connectedComponent x, c ≠ a ∧ c ≠ b := by
    have h3 : (range fun i => g (spherePts i)) ⊆ connectedComponent x := by
      rintro _ ⟨i, rfl⟩; exact hg.range_eq ▸ mem_range_self _
    by_contra hcon
    push Not at hcon
    have h4 : (range fun i => g (spherePts i)) ⊆ {a, b} := fun c hc => by
      by_cases h : c = a
      · exact Or.inl h
      · exact Or.inr (hcon c (h3 hc) h)
    have h5 := ncard_le_ncard h4 (by simp)
    have h6 : (range fun i => g (spherePts i)).ncard = Nat.card (Fin 3) :=
      ncard_range_of_injective (hg.inj.comp spherePts_injective)
    rw [h6, ncard_pair hab] at h5
    simp at h5
  obtain ⟨g', hg', h'⟩ := exists_spherePar_three hg (b := ![a, b, c]) (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; first
      | exact hab h | exact hab h.symm | exact h1 h | exact h1 h.symm | exact h2 h | exact h2 h.symm))
    (by intro i; fin_cases i <;> assumption)
  exact ⟨g', hg', h' 0, h' 1⟩

/-- The parametrization is holomorphic: read in a holomorphic coordinate of the sphere. -/
theorem spherePar_holInto {x : X.S} {g : S2 → X.S} (hg : P1soPar X x g) {ψ : OpenPartialHomeomorph S2 ℂ}
    (hψ : HolChart jStd ψ) {z : ℂ} (hz : z ∈ ψ.target) : HolInto X (fun z => g (ψ.symm z)) z := by
  obtain ⟨φ, hφ, h2, h3, h4, h5⟩ := exists_sphereChart hg hψ
  have hs : φ.source ∈ 𝓝 (φ.symm z) := φ.open_source.mem_nhds (φ.map_target (h2 ▸ hz))
  refine ⟨?_, φ, hφ, ?_, ?_⟩
  · exact (φ.continuousAt_symm (h2 ▸ hz)).congr (Eventually.of_forall h4)
  · change g (ψ.symm z) ∈ _; rw [← h4]; exact φ.map_target (h2 ▸ hz)
  · refine analyticAt_id.congr ?_
    filter_upwards [ψ.open_target.mem_nhds hz] with w hw
    rw [h5 _ (ψ.map_target hw), ψ.right_inv hw]; rfl

/-! ## 3. The surface as an attached sphere -/

open Classical in
/-- **A noded surface as an attached sphere.**  Let the component `Z` of the nodal point `x` be a sphere, the
partner `y` of `x` a point of another component, and `p ≠ x` a point of `Z` such that all nodal and marked
points on `Z` are among `x` and `p`.  Then `X` is obtained from a noded surface `X'`, the part `S ∖ Z` with
`y` in the role of `p`, by attaching a sphere at `y`. -/
theorem exists_attachIso_of_sphere {x : nodalPts X} {p : X.S}
    (hZ : SimplyConnectedSpace (connectedComponent x.1)) (hy : (partner x).1 ∉ connectedComponent x.1)
    (hp : p ∈ connectedComponent x.1) (hpx : p ≠ x.1)
    (hn : ∀ q ∈ nodalPts X, q ∈ connectedComponent x.1 → q = x.1 ∨ q = p)
    (hm : ∀ i, X.marked i ∈ connectedComponent x.1 → X.marked i = p) :
    ∃ (X' : NodalSurface m) (y' : X'.S) (Φ : (attach X' y').Iso X), Φ.φ (Sum.inr inftyS) = x.1 ∧
      Φ.φ (Sum.inr zeroS) = p ∧ Φ.φ (Sum.inl y') = (partner x).1 ∧
      Φ.φ '' range Sum.inl = (connectedComponent x.1)ᶜ := by
  set Z := connectedComponent x.1 with hZdef
  set y := (partner x).1 with hydef
  obtain ⟨g₀, hg₀⟩ := exists_spherePar hZ
  obtain ⟨g, hg, hgi, hg0⟩ := exists_spherePar_two hg₀ hpx.symm mem_connectedComponent hp
  have hZc : IsClopen Z := ⟨isClosed_connectedComponent, p1ut_isOpen_comp X x.1⟩
  have hxy : s(x.1, y) ∈ X.nodes := pair_mem x
  have hyn : y ∈ nodalPts X := (partner x).2
  -- the substitution of `y` for `p`
  set σ : X.S → X.S := fun q => if q = p then y else q with hσ
  set τ : X.S → X.S := fun q => if q = y then p else q with hτ
  have hτσ : ∀ q, q ≠ y → τ (σ q) = q := fun q hq => by
    by_cases h : q = p
    · simp [hσ, hτ, h]
    · simp [hσ, hτ, h, hq]
  set N₀ : Set (Sym2 X.S) := X.nodes \ {s(x.1, y)} with hN₀
  have hoff : ∀ e ∈ N₀, ∀ a ∈ e, a ≠ x.1 ∧ a ≠ y := fun e he a ha => by
    constructor
    · rintro rfl; exact he.2 (X.disjoint _ he.1 _ hxy _ ha (Sym2.mem_mk_left _ _))
    · rintro rfl; exact he.2 (X.disjoint _ he.1 _ hxy _ ha (Sym2.mem_mk_right _ _))
  have hσW : ∀ q, (q ∈ Z → q = p) → σ q ∈ Zᶜ := fun q h => by
    by_cases h1 : q = p
    · simp only [hσ, h1, if_true]; exact hy
    · simp only [hσ, if_neg h1]; exact fun h2 => h1 (h h2)
  have hN0Z : ∀ e ∈ N₀, ∀ a ∈ e, a ∈ Z → a = p := fun e he a ha haZ =>
    (hn a ⟨e, he.1, ha⟩ haZ).resolve_left (hoff e he a ha).1
  have hMy : ∀ i, X.marked i ≠ y := fun i h => X.marked_not_nodal i _ hxy (h ▸ Sym2.mem_mk_right _ _)
  have hττ : ∀ e ∈ N₀, Sym2.map τ (Sym2.map σ e) = e := fun e he => by
    rw [Sym2.map_map]
    exact (Sym2.map_congr fun a ha => hτσ a (hoff e he a ha).2).trans (congrFun Sym2.map_id e)
  have hσinj : ∀ a b, a ≠ y → b ≠ y → σ a = σ b → a = b := fun a b ha hb h => by
    rw [← hτσ a ha, h, hτσ b hb]
  obtain ⟨X', ι, hιi, hιr, hιh, hιm, hιn⟩ := exists_clopenPart (X := X) (W := Zᶜ) hZc.compl ⟨y, hy⟩
    (fun i => σ (X.marked i)) (fun i j h => X.marked.injective (hσinj _ _ (hMy i) (hMy j) h))
    (fun i => hσW _ (hm i)) (Sym2.map σ '' N₀) ((X.finite_nodes.subset sdiff_subset).image _)
    (by
      rintro _ ⟨e, he, rfl⟩ a ha
      obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
      exact hσW b (hN0Z e he b hb))
    (by
      rintro _ ⟨e, he, rfl⟩ h
      refine X.not_diag e he.1 ?_
      rw [← hττ e he]
      exact Sym2.IsDiag.map h)
    (by
      rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ a ha ha'
      obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
      obtain ⟨b', hb', h⟩ := Sym2.mem_map.1 ha'
      obtain rfl := hσinj _ _ (hoff e' he' b' hb').2 (hoff e he b hb).2 h
      rw [X.disjoint e he.1 e' he'.1 b' hb hb'])
    (by
      rintro i _ ⟨e, he, rfl⟩ h
      obtain ⟨b, hb, h⟩ := Sym2.mem_map.1 h
      obtain rfl := hσinj _ _ (hoff e he b hb).2 (hMy i) h
      exact X.marked_not_nodal i e he.1 hb)
    (by
      intro U hUW hU hne hsat
      set V : Set X.S := U ∪ (if y ∈ U then Z else ∅) with hV
      have hVc : IsClopen V := by
        refine hU.union ?_
        split_ifs
        · exact hZc
        · exact isClopen_empty
      have hVW : ∀ a ∈ V, a ∈ Zᶜ → a ∈ U := fun a ha haW => by
        rcases ha with h | h
        · exact h
        · split_ifs at h
          · exact absurd h haW
          · exact h.elim
      have h1 : V = univ := by
        refine eq_univ_of_isClopen_saturated hVc (hne.mono subset_union_left) fun a b hab ha => ?_
        by_cases he : s(a, b) = s(x.1, y)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ha with h | h
            · exact absurd mem_connectedComponent (hUW h)
            · split_ifs at h with h2
              · exact Or.inl h2
              · exact h.elim
          · have := hVW _ ha hy
            right; rw [if_pos this]; exact mem_connectedComponent
        have he' : s(a, b) ∈ N₀ := ⟨hab, he⟩
        have ha' := hN0Z _ he' a (Sym2.mem_mk_left _ _)
        have hb' := hN0Z _ he' b (Sym2.mem_mk_right _ _)
        have h3 : σ a ∈ U := by
          by_cases h : a ∈ Z
          · have h2 := ha' h
            rcases ha with h4 | h4
            · exact absurd h (hUW h4)
            · split_ifs at h4 with h5
              · simp only [hσ, h2, if_true]; exact h5
              · exact h4.elim
          · have h2 : a ≠ p := fun h2 => h (h2 ▸ hp)
            simp only [hσ, if_neg h2]; exact hVW a ha h
        have h4 : σ b ∈ U := hsat _ _ ⟨_, he', by rw [Sym2.map_mk]⟩ h3
        by_cases h : b = p
        · simp only [hσ, h, if_true] at h4
          right; rw [if_pos h4, h]; exact hp
        · simp only [hσ, if_neg h] at h4
          exact Or.inl h4
      exact Subset.antisymm hUW fun a ha => hVW a (h1 ▸ mem_univ a) ha)
  obtain ⟨y', hy'⟩ : ∃ y', ι y' = y := by have : y ∈ Zᶜ := hy; rwa [← hιr] at this
  -- the map
  set F : (attach X' y').S → X.S := Sum.elim ι g with hF
  have hgZ : ∀ q, g q ∈ Z := fun q => by
    have h := mem_range_self (f := g) q; rwa [hg.range_eq] at h
  have hιZ : ∀ q, ι q ∉ Z := fun q => by have : ι q ∈ Zᶜ := hιr ▸ mem_range_self q; exact this
  have hbij : Bijective F := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (hιi h)
      · exact absurd (show ι a ∈ Z by rw [show ι a = g b from h]; exact hgZ b) (hιZ a)
      · exact absurd (show ι b ∈ Z by rw [← show g a = ι b from h]; exact hgZ a) (hιZ b)
      · exact congrArg Sum.inr (hg.inj h)
    · intro q
      by_cases h : q ∈ Z
      · have h : q ∈ connectedComponent x.1 := h
        rw [← hg.range_eq] at h; obtain ⟨a, rfl⟩ := h; exact ⟨Sum.inr a, rfl⟩
      · have h : q ∈ Zᶜ := h
        rw [← hιr] at h; obtain ⟨a, rfl⟩ := h; exact ⟨Sum.inl a, rfl⟩
  have hhol : ∀ q, HolMapAt (attach X' y') X F q := by
    rintro (a | a)
    · obtain ⟨φ, hφ, ha, hh⟩ := hιh a
      have h1 : HolChart (X'.j.sum jStd) (chartInl φ : OpenPartialHomeomorph (X'.S ⊕ S2) ℂ) :=
        holChart_chartInl ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
      refine ⟨(chartInl φ : OpenPartialHomeomorph (X'.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨a, ha, rfl⟩, ?_⟩
      have h2 : (chartInl φ : OpenPartialHomeomorph (X'.S ⊕ S2) ℂ) (Sum.inl a) = φ a := chartInl_apply a
      exact h2.symm ▸ hh
    · have key : ∀ ψ : OpenPartialHomeomorph S2 ℂ, HolChart jStd ψ → a ∈ ψ.source →
          HolMapAt (attach X' y') X F (Sum.inr a) := fun ψ hψ ha => by
        have h1 : HolChart (X'.j.sum jStd) (chartInr ψ : OpenPartialHomeomorph (X'.S ⊕ S2) ℂ) :=
          holChart_chartInr hψ
        refine ⟨(chartInr ψ : OpenPartialHomeomorph (X'.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨a, ha, rfl⟩, ?_⟩
        have h2 : (chartInr ψ : OpenPartialHomeomorph (X'.S ⊕ S2) ℂ) (Sum.inr a) = ψ a := chartInr_apply a
        exact h2.symm ▸ spherePar_holInto hg hψ (ψ.map_source ha)
      by_cases h : a = inftyS
      · exact key etaS holChart_etaS (h ▸ inftyS_mem_etaS)
      · exact key zetaS holChart_zetaS (mem_zetaS_source.2 h)
  let H : (attach X' y').S ≃ₜ X.S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)
    (continuous_iff_continuousAt.2 fun w => (hhol w).continuousAt)
  have hpt : ∀ q, F (attachPt X' y' q) = τ (ι q) := fun q => by
    by_cases h : q = y'
    · rw [h, attachPt_self, hy']; simp only [hτ, if_true]; exact hg0
    · rw [attachPt_of_ne h]
      have : ι q ≠ y := fun h1 => h (hιi (h1.trans hy'.symm))
      simp only [hτ, if_neg this]; rfl
  refine ⟨X', y', isoOfHol H hhol (holMapAt_symm_homeomorph H hhol) (fun i => ?_) ?_, hgi, hg0, hy', ?_⟩
  · exact (hpt _).trans ((congrArg τ (hιm i)).trans (hτσ _ (hMy i)))
  · change Sym2.map F '' attachNodes X' y' = X.nodes
    rw [attachNodes]
    refine (image_insert_eq (f := Sym2.map F)).trans ?_
    have e1 : Sym2.map F '' (Sym2.map (attachPt X' y') '' X'.nodes) = N₀ := by
      refine (image_comp (Sym2.map F) (Sym2.map (attachPt X' y')) X'.nodes).symm.trans ?_
      have e2 : (Sym2.map F ∘ Sym2.map (attachPt X' y')) = Sym2.map τ ∘ Sym2.map ι := by
        funext e
        induction e with
        | h a b => exact congrArg₂ (fun a b : X.S => s(a, b)) (hpt a) (hpt b)
      rw [e2, image_comp, hιn, image_image]
      exact (image_congr hττ).trans (image_id' _)
    have e3 : Sym2.map F (newNode X' y') = s(x.1, y) := by
      change s(ι y', g inftyS) = _
      rw [hgi, hy', Sym2.eq_swap]
    refine (congrArg₂ insert e3 e1).trans ?_
    rw [hN₀, insert_sdiff_singleton, insert_eq_of_mem hxy]
  · change F '' range Sum.inl = Zᶜ
    exact (range_comp F Sum.inl).symm.trans hιr

end GWMemoir.General

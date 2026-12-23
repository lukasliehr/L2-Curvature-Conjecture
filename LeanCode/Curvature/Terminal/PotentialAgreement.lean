import Curvature.Green.Weak.Unique
import Curvature.Strategy.NormalGraph.LabelFields
import Curvature.Strategy.Restrict.Inverse
import Curvature.Terminal.FramedProducts

/-!
# Identification of potentials on common leaves

Lemma `st:fd198-2:potential-agreement`. On a leaf the spatial connection entries are the second
form and the leaf connection in the frame, so they depend only on the metric, the second form and
the frame of this leaf. Two slice-normalized potentials then solve the same weak equation in the
same class, and uniqueness identifies them. Smooth representatives agree at every point, and so do
their jets at time zero if all leaves over an interval `[0,h]` agree.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal

open Bel (ChartPoint)
open Harmonic (X volumeMeasure)
open NormalLapse.Product (G)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (framed)
open Strategy (Slab Pair IsInverse pairing)
open Strategy.NormalGraph (parametrization)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

section Leaf

variable {a a' t t' : ℝ}

/-- The leaves at the times `t` and `t'` of two framed products have the same metric, the same
second form and the same spatial frame in the common labels. -/
structure CommonLeaf (B : Framed a) (B' : Framed a') (t t' : ℝ) : Prop where
  time : t ∈ Icc 0 a
  time' : t' ∈ Icc 0 a'
  metric (x : X) : B.g (t,x) = B'.g (t',x)
  second (x u v : X) : B.k (t,x) u v = B'.k (t',x) u v
  frame (i : Fin 3) (x : X) : (B.e i.succ (t,x)).2 = (B'.e i.succ (t',x)).2

/-- The spatial derivative at a point of the slab is the derivative on the leaf. -/
theorem leaf_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : Framed a)
    {f : ChartPoint → V} (hf : ContDiffOn ℝ ∞ f (slab a)) (ht : t ∈ Icc 0 a) (x v : X) :
    fderivWithin ℝ f (slab a) (t,x) (0,v) = fderiv ℝ (fun y : X => f (t,y)) x v :=
  (DFunLike.congr_fun (Optical.AngularGeometry.NormalSlab.slice_deriv (J := B.times) (E := X)
    (z := (t,x)) ht (hf.differentiableOn (by simp) _ ⟨ht,mem_univ _⟩)).fderiv v).symm

/-- The independent entries of the curl of the spatial connection in the labels. -/
def labelCurl (B : Framed a) (p : Fin 3 × Pair) (z : ChartPoint) : ℝ :=
  ∑ j : Fin 3, ∑ l : Fin 3, WeylArray.epsilon p.1 j l * B.d B.pairs (j,(l,p.2)) z

namespace CommonLeaf

variable {B : Framed a} {B' : Framed a'} (h : CommonLeaf B B' t t')
include h

theorem frame_eq (i : Fin 3) (x : X) : B.e i.succ (t,x) = B'.e i.succ (t',x) := by
  rw [B.e_succ ⟨h.time,mem_univ _⟩ i,B'.e_succ ⟨h.time',mem_univ _⟩ i,h.frame i x]

theorem leafMetric : B.leafMetric t = B'.leafMetric t' := funext h.metric

/-- The entries of the leaf connection in the frame. -/
theorem rotation (i m l : Fin 3) (x : X) :
    B.A i.succ (t,x) m.succ l.succ = B'.A i.succ (t',x) m.succ l.succ := by
  have hz : (t,x) ∈ slab a := ⟨h.time,mem_univ _⟩
  have hz' : (t',x) ∈ slab a' := ⟨h.time',mem_univ _⟩
  have hd : fderivWithin ℝ (B.e l.succ) (slab a) (t,x) (B.e i.succ (t,x)) =
      fderivWithin ℝ (B'.e l.succ) (slab a') (t',x) (B'.e i.succ (t',x)) := by
    rw [B.e_succ hz i,B'.e_succ hz' i,leaf_fderiv B (B.e_smooth l.succ) h.time,
      leaf_fderiv B' (B'.e_smooth l.succ) h.time',h.frame i x]
    exact congrArg (fun f : X → ChartPoint => fderiv ℝ f x (B'.e i.succ (t',x)).2)
      (funext fun y => h.frame_eq l y)
  have h₁ := B.leaf_frame hz i l
  have h₂ := B'.leaf_frame hz' i l
  have h₃ : (∑ m : Fin 3, B.A i.succ (t,x) m.succ l.succ • (B'.e m.succ (t',x)).2) =
      ∑ m : Fin 3, B'.A i.succ (t',x) m.succ l.succ • (B'.e m.succ (t',x)).2 := by
    rw [← h₂,← hd]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => by rw [h.frame m x]) (h₁.symm.trans ?_)
    change _ + Chart.christoffel (B.leafMetric t) x _ _ =
      _ + Chart.christoffel (B'.leafMetric t') x _ _
    rw [h.leafMetric,h.frame i x,h.frame l x]
  have hi := Fintype.linearIndependent_iff.mp (B'.spatial_independent hz')
    (fun m => B.A i.succ (t,x) m.succ l.succ - B'.A i.succ (t',x) m.succ l.succ) (by
      simp only [sub_smul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h₃)
  exact sub_eq_zero.mp (hi m)

/-- The spatial connection is a function of the metric, the second form and the frame of the leaf:
`(A_i)_{0j} = k(e_i,e_j)` and `(A_i)_{jl} = g(∇_{e_i} e_l, e_j)`. -/
theorem conn (i : Fin 3) (α β : Fin 4) (x : X) :
    B.conn i.succ α β (t,x) = B'.conn i.succ α β (t',x) := by
  have hz : (t,x) ∈ slab a := ⟨h.time,mem_univ _⟩
  have hz' : (t',x) ∈ slab a' := ⟨h.time',mem_univ _⟩
  have hb {c : ℝ} (D : Framed c) {z : ChartPoint} (hz : z ∈ slab c) (j : Fin 3) :
      D.conn i.succ 0 j.succ z = D.kk i j z := by
    rw [D.kk_eq hz]
    change Connection.sign 0 * _ = _
    simp [Connection.sign]
  have h₀ (j : Fin 3) : B.conn i.succ 0 j.succ (t,x) = B'.conn i.succ 0 j.succ (t',x) := by
    rw [hb B hz,hb B' hz',Framed.kk,Framed.kk,h.second,h.frame i x,h.frame j x]
  refine Fin.cases (Fin.cases ?_ h₀ β) (fun m => Fin.cases ?_ (fun l => ?_) β) α
  · rw [B.conn_diag hz,B'.conn_diag hz']
  · rw [B.conn_skew hz,B'.conn_skew hz',h₀]
  · exact congrArg (Connection.sign m.succ * ·) (h.rotation i m l x)

theorem curl (p : Fin 3 × Pair) (x : X) : labelCurl B p (t,x) = labelCurl B' p (t',x) := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    congrArg (WeylArray.epsilon p.1 j l * ·) ?_
  change fderivWithin ℝ (B.pairs (l,p.2)) (slab a) (t,x) (B.e j.succ (t,x)) =
    fderivWithin ℝ (B'.pairs (l,p.2)) (slab a') (t',x) (B'.e j.succ (t',x))
  rw [B.e_succ ⟨h.time,mem_univ _⟩ j,B'.e_succ ⟨h.time',mem_univ _⟩ j,
    leaf_fderiv B (B.pairs_smooth _) h.time,leaf_fderiv B' (B'.pairs_smooth _) h.time',
    h.frame j x]
  exact congrArg (fun f : X → ℝ => fderiv ℝ f x (B'.e j.succ (t',x)).2)
    (funext fun y => h.conn l _ _ y)

end CommonLeaf

end Leaf

section Labels

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

theorem curl_label (p : Fin 3 × Pair) {z : ChartPoint} (hz : z ∈ slab S.τ) :
    labelCurl (framed P S.setting) p z = S.curlA p (F z) := by
  change _ = ∑ j : Fin 3, ∑ l : Fin 3, WeylArray.epsilon p.1 j l *
    S.d j.succ (S.A (l,p.2)) (F z)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    congrArg (WeylArray.epsilon p.1 j l * ·) ?_
  exact Optical.Lapse.Labels.D_push (S.A_smooth (l,p.2))
    (fun _ hy => Optical.Lapse.Labels.conn_push hy _ _ _) hz j.succ

/-- The labels of the leaf at time `s`. -/
def leafLabel (s : S.J) : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf s :=
  (parametrization P).diffeo S.maximal.space s

theorem leafLabel_val (s : S.J) (x : X) : (leafLabel S P s x).val = F (s,x) := rfl

theorem leafLabel_metric (s : S.J) :
    inducedField S₃ S₃ (leafLabel S P s) (S.h s) = G A₄ S.g F s :=
  ((parametrization P).metric_pullback S.maximal.space s).symm

/-- `u` is the class of the slice-normalized potential with index `p` on the leaf at time `s`. -/
def LeafPotential (s : S.J) (p : Fin 3 × Pair) (u : S.Leaf s → ℝ) : Prop :=
  IsInverse (S.riemannian s) (pairing (S.riemannian s) fun z => S.curlA p z.val) u

/-- The potential in the labels solves the equation with the source and the metric in the
labels. -/
theorem LeafPotential.label {s : S.J} {p : Fin 3 × Pair} {u : S.Leaf s → ℝ}
    (hu : LeafPotential S s p u) :
    IsInverse (P.slice_metric s.property) (pairing (P.slice_metric s.property) fun x =>
      labelCurl (framed P S.setting) p (s,x)) (u ∘ leafLabel S P s) := by
  refine hu.pull (leafLabel S P s) (P.slice_metric s.property) (S.riemannian s)
    (leafLabel_metric S P s) fun v => ?_
  have hm := Green.pull_volume (leafLabel S P s) (P.slice_metric s.property) (S.riemannian s)
    (leafLabel_metric S P s)
  refine Eq.trans ?_ (hm.integral_comp (leafLabel S P s).toHomeomorph.measurableEmbedding
    fun z => S.curlA p z.val * v z)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hz : ((s:ℝ),x) ∈ slab S.τ := ⟨s.property,mem_univ _⟩
  exact congrArg (· * v (leafLabel S P s x)) (curl_label S P p hz)

end Labels

section Agreement

private theorem inverse_agree {g g' : BilinearField S₃ X} (hg : IsRiemannian S₃ g)
    (hg' : IsRiemannian S₃ g') (h : g = g') {f f' w w' : X → ℝ} (hf : f = f')
    (hw : IsInverse hg (pairing hg f) w) (hw' : IsInverse hg' (pairing hg' f') w') :
    w =ᵐ[volumeMeasure hg] w' ∧ (∀ {q q' : Green.Covector X},
      Green.WeakDifferential hg univ w q → Green.WeakDifferential hg' univ w' q' →
        ∀ᵐ x ∂volumeMeasure hg, q x = q' x) ∧
      (Continuous w → Continuous w' → w = w') := by
  subst h
  subst hf
  have he : w =ᵐ[volumeMeasure hg] w' := hw'.ae_eq hw
  refine ⟨he,fun hq hq' => ?_,fun hc hc' => ?_⟩
  · have := hq.unique_of_ae hq' (by rwa [Measure.restrict_univ])
    rwa [Measure.restrict_univ] at this
  · haveI : (volumeMeasure hg).IsOpenPosMeasure := ⟨fun _ ho hn => (Coarea.volume_open_pos
      (EuclideanSpace.basisFun (Fin 3) ℝ) hg ho hn).ne'⟩
    exact (Continuous.ae_eq_iff_eq (volumeMeasure hg) hc hc').mp he

/-- Derivatives at time zero within `[0,b]` depend only on the values over some `[0,h]`. -/
theorem jets_zero {f f' : ChartPoint → ℝ} {h b b' : ℝ} (h₀ : 0 < h) (hb : 0 < b) (hb' : 0 < b')
    (he : EqOn f f' (Icc 0 h ×ˢ univ)) (m : ℕ) (x : X) :
    iteratedFDerivWithin ℝ m f (Icc 0 b ×ˢ univ) ((0:ℝ),x) =
      iteratedFDerivWithin ℝ m f' (Icc 0 b' ×ˢ univ) ((0:ℝ),x) := by
  have hs {c : ℝ} (hc : 0 < c) : (Icc 0 c ×ˢ univ : Set ChartPoint) =ᶠ[𝓝 ((0:ℝ),x)]
      (Icc 0 h ×ˢ univ : Set ChartPoint) := by
    have hn : ∀ᶠ z : ChartPoint in 𝓝 ((0:ℝ),x), z.1 < min c h :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const (lt_min hc h₀)
    filter_upwards [hn] with z hz
    exact propext ⟨fun hm => ⟨⟨hm.1.1,hz.le.trans (min_le_right _ _)⟩,mem_univ _⟩,
      fun hm => ⟨⟨hm.1.1,hz.le.trans (min_le_left _ _)⟩,mem_univ _⟩⟩
  rw [iteratedFDerivWithin_congr_set (hs hb),iteratedFDerivWithin_congr_set (hs hb')]
  exact iteratedFDerivWithin_congr he ⟨⟨le_rfl,h₀.le⟩,mem_univ _⟩ m

universe u v
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    (S' : Slab.{v}) {F' : ℝ × X → S'.M}
    (P' : NormalLapse.Product (V := X) A₄ S'.g S'.J S'.t F')

/-- **Lemma** `st:fd198-2:potential-agreement` for two framed slabs with normal labels in `ℝ³`. On a
common leaf the classes in `L⁶` agree almost everywhere, together with their weak differentials
in `L²`. Continuous, in particular smooth, representatives agree at every point. If all leaves
over `[0,h]`, `h > 0`, agree, then representatives that are jointly smooth in the labels have the
same jets at time zero. The upper ends `b, b'` of the time intervals for the one-sided derivatives
are arbitrary. The Coulomb condition is not used. -/
theorem potential_agreement :
    (∀ {s : S.J} {s' : S'.J}, CommonLeaf (framed P S.setting) (framed P' S'.setting) s s' →
      ∀ (p : Fin 3 × Pair) {w : S.Leaf s → ℝ} {w' : S'.Leaf s' → ℝ},
        LeafPotential S s p w → LeafPotential S' s' p w' →
          (MemLp (w ∘ leafLabel S P s) 6 (volumeMeasure (P.slice_metric s.property)) ∧
            w ∘ leafLabel S P s =ᵐ[volumeMeasure (P.slice_metric s.property)]
              w' ∘ leafLabel S' P' s') ∧
          (∀ {q : Green.Covector (S.Leaf s)} {q' : Green.Covector (S'.Leaf s')},
            Green.WeakDifferential (S.riemannian s) univ w q →
            Green.WeakDifferential (S'.riemannian s') univ w' q' →
              ∀ᵐ x ∂volumeMeasure (P.slice_metric s.property),
                Green.pullCovector (leafLabel S P s) q x =
                  Green.pullCovector (leafLabel S' P' s') q' x) ∧
          (Continuous w → Continuous w' →
            ∀ x, w (leafLabel S P s x) = w' (leafLabel S' P' s' x))) ∧
    ∀ {h : ℝ}, 0 < h →
      (∀ t ∈ Icc 0 h, CommonLeaf (framed P S.setting) (framed P' S'.setting) t t) →
      ∀ {V : Fin 3 × Pair → S.M → ℝ} {V' : Fin 3 × Pair → S'.M → ℝ},
        S.IsPotential (Icc 0 h) V → S'.IsPotential (Icc 0 h) V' →
        (∀ p, ContDiffOn ℝ ∞ (fun z => V p (F z)) (Icc 0 h ×ˢ univ)) →
        (∀ p, ContDiffOn ℝ ∞ (fun z => V' p (F' z)) (Icc 0 h ×ˢ univ)) →
        ∀ p, (∀ t ∈ Icc 0 h, ∀ x, V p (F (t,x)) = V' p (F' (t,x))) ∧
          ∀ {b b' : ℝ}, 0 < b → 0 < b' → ∀ (m : ℕ) (x : X),
            iteratedFDerivWithin ℝ m (fun z => V p (F z)) (Icc 0 b ×ˢ univ) ((0:ℝ),x) =
              iteratedFDerivWithin ℝ m (fun z => V' p (F' z)) (Icc 0 b' ×ˢ univ) ((0:ℝ),x) := by
  have key {s : S.J} {s' : S'.J}
      (h : CommonLeaf (framed P S.setting) (framed P' S'.setting) s s') (p : Fin 3 × Pair)
      {w : S.Leaf s → ℝ} {w' : S'.Leaf s' → ℝ} (hw : LeafPotential S s p w)
      (hw' : LeafPotential S' s' p w') :=
    inverse_agree (P.slice_metric s.property) (P'.slice_metric s'.property) (funext h.metric)
      (funext fun x => h.curl p x) (LeafPotential.label S P hw) (LeafPotential.label S' P' hw')
  refine ⟨fun {s s'} h p w w' hw hw' =>
    ⟨⟨(LeafPotential.label S P hw).solution.six,(key h p hw hw').1⟩,
      fun {q q'} hq hq' => ?_,fun hc hc' => ?_⟩,fun {h} h₀ hc V V' hV hV' hs hs' p => ?_⟩
  · exact (key h p hw hw').2.1
      (hq.pull (leafLabel S P s) (P.slice_metric s.property) (S.riemannian s)
        (leafLabel_metric S P s))
      (hq'.pull (leafLabel S' P' s') (P'.slice_metric s'.property) (S'.riemannian s')
        (leafLabel_metric S' P' s'))
  · exact congrFun ((key h p hw hw').2.2 (hc.comp (leafLabel S P s).continuous)
      (hc'.comp (leafLabel S' P' s').continuous))
  · have hl {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 h ×ˢ univ)) {t : ℝ}
        (ht : t ∈ Icc 0 h) : Continuous fun x : X => f (t,x) :=
      continuousOn_univ.mp (hf.continuousOn.comp (by fun_prop) fun x _ => ⟨ht,mem_univ _⟩)
    have he : ∀ t ∈ Icc 0 h, ∀ x, V p (F (t,x)) = V' p (F' (t,x)) := fun t ht x =>
      congrFun ((key (s := ⟨t,(hc t ht).time⟩) (s' := ⟨t,(hc t ht).time'⟩) (hc t ht) p
        (hV _ ht p) (hV' _ ht p)).2.2 (hl (hs p) ht) (hl (hs' p) ht)) x
    exact ⟨he,fun hb hb' m x => jets_zero h₀ hb hb' (fun z hz => he z.1 hz.1 z.2) m x⟩

end Agreement

section Development

open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData label_product)
open Temporal (Leaf)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F}
    {M' : Type v} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 4) M']
    [IsManifold (𝓡∂ 4) ∞ M'] [T2Space M'] [SecondCountableTopology M']
    {a' : ℝ} {ha' : 0 < a'} {g' : BilinearField (𝓡∂ 4) M'} {t' : M' → ℝ}
    [∀ s : interval ha', ChartedSpace X (Leaf (interval ha').toDomain t' s)]
    [∀ s : interval ha', IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha').toDomain t' s)]
    {g₁ k₁ : BilinearField 𝓘(ℝ,X) X} {H' : SpaceData g₁ k₁} {ι' : X → M'} {F' : ℝ × X → M'}
    {d' : Development H'.datum (𝓡∂ 4) (interval ha') g' t' ι' F'}

/-- The smooth potentials of two framed developments agree on every common leaf. If the leaves
over some `[0,h]`, `h > 0`, are common, they have the same jets at time zero in the labels, taken
in the whole products `[0,a] × ℝ³` and `[0,a'] × ℝ³`. -/
theorem FramedDevelopment.potential_agreement (P : FramedDevelopment ha d)
    (P' : FramedDevelopment ha' d') {V : Fin 3 × Pair → M → ℝ} {V' : Fin 3 × Pair → M' → ℝ}
    (hV : P.IsPotential V) (hV' : P'.IsPotential V') (p : Fin 3 × Pair) :
    (∀ {s s' : ℝ}, CommonLeaf P.product P'.product s s' →
      ∀ x, V p (F (s,x)) = V' p (F' (s',x))) ∧
    ∀ {h : ℝ}, 0 < h → (∀ t ∈ Icc 0 h, CommonLeaf P.product P'.product t t) →
      ∀ (m : ℕ) (x : X),
        iteratedFDerivWithin ℝ m (fun z => V p (F z)) (Icc 0 a ×ˢ univ) ((0:ℝ),x) =
          iteratedFDerivWithin ℝ m (fun z => V' p (F' z)) (Icc 0 a' ×ˢ univ) ((0:ℝ),x) := by
  have L := label_product ha d P.smooth
  have L' := label_product ha' d' P'.smooth
  have h := Terminal.potential_agreement P.slab (F := F) L P'.slab (F' := F') L'
  have hc {f : M → ℝ} (hf : SmoothScalar (𝓡∂ 4) f) (s : interval ha) :
      Continuous fun z : Leaf (interval ha).toDomain t s => f z.val :=
    hf.mdifferentiable.continuous.comp continuous_subtype_val
  have hc' {f : M' → ℝ} (hf : SmoothScalar (𝓡∂ 4) f) (s : interval ha') :
      Continuous fun z : Leaf (interval ha').toDomain t' s => f z.val :=
    hf.mdifferentiable.continuous.comp continuous_subtype_val
  have he {s s' : ℝ} (hs : CommonLeaf P.product P'.product s s') (x : X) :
      V p (F (s,x)) = V' p (F' (s',x)) :=
    (h.1 (s := ⟨s,hs.time⟩) (s' := ⟨s',hs.time'⟩) hs p (hV.potential ⟨s,hs.time⟩ hs.time p)
      (hV'.potential ⟨s',hs.time'⟩ hs.time' p)).2.2 (hc (hV.smooth p) _) (hc' (hV'.smooth p) _) x
  exact ⟨he,fun {h} h₀ hs m x => jets_zero h₀ ha ha' (fun z hz => he (hs z.1 hz.1) z.2) m x⟩

end Development

end Curvature.Terminal

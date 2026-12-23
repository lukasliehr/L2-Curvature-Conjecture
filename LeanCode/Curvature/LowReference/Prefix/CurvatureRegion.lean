import Curvature.Bel.Comparison.Observer
import Curvature.Bel.VacuumCurrent
import Curvature.Geometry.Current.OneForm
import Curvature.ProductSlab.Regions.Divergence
import Curvature.Strategy.Framed.Setting

/-!
# The Bel–Robinson current of a framed normal product

For `st:fd180-2:curvature`. The open slab `(0,s) × ℝ³` of a vacuum maximal product is a comparison
chart in the sense of `st:fd021-1:region`. The components of the Bel–Robinson tensor in the adapted
frame are quadratic polynomials in the entries of the curvature. So the current `-(Q(·,T,T,T))^♯` is
smooth up to both caps, and its divergence is `3 (Q_{i000} e_i(log n) + Q_{ij00} k_ij)`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace ChartSmooth)
open Connection (sign)

/-! ### The open slab -/

/-- The open slab `(0,s) × ℝ³`. -/
abbrev openSlab (s : ℝ) : Set ChartPoint := Ioo 0 s ×ˢ univ

theorem openSlab_open (s : ℝ) : IsOpen (openSlab s) := isOpen_Ioo.prod isOpen_univ

theorem openSlab_subset (s : ℝ) : openSlab s ⊆ slab s :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1,mem_univ _⟩

theorem within_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} {z : ChartPoint}
    (hz : z ∈ openSlab s) (f : ChartPoint → F) :
    fderivWithin ℝ f (openSlab s) z = fderivWithin ℝ f (slab s) z := by
  have h := (openSlab_open s).mem_nhds hz
  rw [fderivWithin_of_mem_nhds h,fderivWithin_of_mem_nhds (mem_of_superset h (openSlab_subset s))]

/-- The chart of the open slab as a comparison shape with an empty region. -/
def openShape (s : ℝ) : Bel.Region.Shape where
  W := openSlab s
  relative := false
  final := 0
  speed := 0
  radius := -1
  height _ := 0

theorem openShape_O (s : ℝ) : (openShape s).O = openSlab s := by
  have h : (openShape s).allowed = univ :=
    eq_univ_of_forall fun _ h => absurd h Bool.false_ne_true
  rw [Bel.Region.Shape.O,h,inter_univ]
  rfl

theorem openShape_omega (s : ℝ) : (openShape s).omega = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h : ‖p.2‖ + 0 * p.1 ≤ -1 := hp.2.2.2
  linarith [norm_nonneg p.2]

theorem openShape_side (s : ℝ) {z : ChartPoint} : z ∉ (openShape s).side := fun h =>
  (openShape_omega s).le h.1

/-- The empty input graph. -/
def emptyGraph (g : ChartPoint → Chart.Form ChartPoint) (T : ChartPoint → ChartPoint) :
    Bel.Region.Graph g T :=
  letI : ChartedSpace ChartSpace (∅ : Set ChartPoint) := ChartedSpace.empty _ _
  { points := ∅
    H := ChartSpace
    I := 𝓘(ℝ,ChartSpace)
    atlas := fun p => p.property.elim
    smooth := fun p => p.property.elim
    extension := fun p => p.property.elim
    graph := injOn_empty _
    immersion := fun p => p.property.elim
    spacelike :=
      { symm := fun p => p.property.elim
        nondegenerate := fun p => p.property.elim
        entries := fun p => p.property.elim
        positive := fun p => p.property.elim }
    normal := T
    normal_smooth := fun p => p.property.elim
    unit := fun _ hp => hp.elim
    future := fun _ hp => hp.elim
    perpendicular := fun p => p.property.elim }

namespace Framed

variable {s : ℝ} (B : Framed s) {z : ChartPoint}

theorem open_metric : Chart.IsMetricOn B.metric (openSlab s) where
  isOpen := openSlab_open s
  smooth := B.metric_smooth.mono (openSlab_subset s)
  symm _ hz := B.metric_symm (openSlab_subset s hz)
  invertible _ hz := B.metric_invertible (openSlab_subset s hz)

/-- The curvature of the coordinate metric in the open slab. -/
theorem open_curvature (hz : z ∈ openSlab s) (X Y Z W : ChartPoint) :
    Chart.curvatureValue B.metric z X Y Z W = B.four z X Y Z W := by
  have h : SlabMetric.Germ B.slabMetric z B.metric (openSlab s) :=
    ⟨hz,B.open_metric,fun _ _ => rfl⟩
  have hc : Chart.curvatureOp (Chart.christoffel B.metric) z = B.curvature z :=
    h.curvature_eq ⟨openSlab_subset s hz,hz⟩
  rw [Chart.curvatureValue,hc]
  rfl

theorem open_ricci (hv : B.Vacuum) (hz : z ∈ openSlab s) : Chart.ricci B.metric z = 0 := by
  have hz' := openSlab_subset s hz
  refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
  refine (B.open_metric.ricci_signed hz (ε := sign) Connection.sign_mul (b := B.frame z)
    (fun i j => B.ortho z hz' i j) X Y).trans ?_
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (hv z hz' X Y)
  rw [B.open_curvature hz]

/-- Covariant derivatives in the open slab. -/
theorem open_derivative (hz : z ∈ openSlab s) (Y : ChartPoint → ChartPoint) (X : ChartPoint) :
    Bel.Region.D (openSlab s) B.metric Y z X = B.derivative Y z X := by
  rw [B.derivative_eq,Bel.Region.D,Bel.Region.D,Bel.Region.connection,Bel.Region.connection,
    within_open hz,within_open hz]

/-- The trace of the second form vanishes in all adapted frames. -/
theorem open_maximal (hm : B.Maximal) (hz : z ∈ openSlab s) {b : Basis Slot ℝ ChartPoint}
    (hb : Observer.LorentzFrame (B.metric z).toBilinForm b 0) (ht : b 0 = B.T z) :
    ∑ i : Spatial, Bel.Region.second (openSlab s) B.metric B.T z (b i.succ) (b i.succ) = 0 := by
  have hz' := openSlab_subset s hz
  let k : LinearMap.BilinForm ℝ ChartPoint :=
    -((B.metric z).toBilinForm.comp (B.derivative B.T z).toLinearMap LinearMap.id)
  have he (v w : ChartPoint) :
      Bel.Region.second (openSlab s) B.metric B.T z v w = k v w := by
    rw [Bel.Region.second,B.open_derivative hz]
    rfl
  have hb' := hb.ortho
  have hf := (B.ortho z hz').ortho
  rw [B.adapted z hz'] at hf
  rw [ht] at hb'
  have h := Current.sum_diagonal hb' hf k
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (f := fun i => k (B.frame z i) (B.frame z i)),ht,
    B.adapted z hz'] at h
  simp_rw [he]
  refine (add_left_cancel h).trans ?_
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (hm z hz')
  conv_lhs => rw [B.frame_succ hz' i]
  rfl

theorem T_smooth_on : ContDiffOn ℝ ∞ B.T (slab s) :=
  (B.e_smooth 0).congr fun _ hz => (B.e_zero hz).symm

private theorem open_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ChartPoint → F} (hf : ContDiffOn ℝ ∞ f (slab s)) : ChartSmooth (openShape s).O f :=
  fun _ hz => ⟨f,openSlab s,openSlab_open s,(openShape_O s).le hz,
    hf.mono (openSlab_subset s),fun _ _ => rfl⟩

/-- The open slab of a vacuum maximal product as comparison region data. The region is empty, and
only the identities on the chart are used. -/
def belRegion (hv : B.Vacuum) (hm : B.Maximal) (hn : ∀ z ∈ slab s, B.n z ≤ 2) : Bel.Region where
  toShape := openShape s
  openW := openSlab_open s
  height_smooth := contDiffOn_const
  compact := (openShape_omega s).symm ▸ isCompact_empty
  g := B.metric
  T := B.T
  n := B.n
  metric z hz := ⟨openSlab s,B.metric,(openShape_O s).le hz,B.open_metric,fun _ _ => rfl,
    B.open_ricci hv ((openShape_O s).le hz)⟩
  frame z hz := ⟨B.frame z,B.ortho z (openSlab_subset s ((openShape_O s).le hz))⟩
  time_timelike z hz := by
    have h := B.n_pos (openSlab_subset s ((openShape_O s).le hz))
    rw [B.metric_apply]
    simp only [map_zero,mul_one,add_zero]
    exact neg_neg_of_pos (by positivity)
  smoothT := open_smooth B.T_smooth_on
  smoothn := open_smooth (regular B.smooth_n)
  lapse z hz := ⟨B.n_pos (openSlab_subset s ((openShape_O s).le hz)),
    hn z (openSlab_subset s ((openShape_O s).le hz))⟩
  unit z hz := by
    have h := B.n_pos (openSlab_subset s ((openShape_O s).le hz))
    rw [B.normal]
    change -B.n z * (B.n z)⁻¹ = -1
    rw [neg_mul,mul_inv_cancel₀ h.ne']
  normal z _ X := B.normal z X
  maximal z hz e he ht := by
    rw [openShape_O] at hz ⊢
    exact B.open_maximal hm hz he ht
  graph := emptyGraph B.metric B.T
  graph_subset := empty_subset _
  initial_subset z hz := ((openShape_omega s).le hz.1).elim
  initial_strict h := absurd h Bool.false_ne_true
  side_nonzero _ hz := (openShape_side s hz).elim
  side_timelike _ hz := (openShape_side s hz).elim
  side_future _ hz := (openShape_side s hz).elim

/-! ### The Bel–Robinson tensor in the frame -/

/-- The entries of the curvature in the adapted frame, as an array with four indices. -/
def frameCurvature (z : ChartPoint) : Components := fun i j k l => B.R (i,j,k,l) z

/-- The components `Q_{αβγδ}` of the Bel–Robinson tensor in the adapted frame. -/
def belArray (z : ChartPoint) : Components :=
  Bel.quadratic (B.frameCurvature z) (WeylArray.leftDual (B.frameCurvature z))

theorem belArray_smooth (a b c d : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => B.belArray z a b c d) (slab s) := by
  have hF (a b c d : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => B.frameCurvature z a b c d) (slab s) := B.R_smooth _
  have hG (a b c d : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => WeylArray.leftDual (B.frameCurvature z) a b c d) (slab s) := by
    simp only [WeylArray.leftDual_apply]
    exact contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul (hF i j c d))
  have hP {H : ChartPoint → Components}
      (h : ∀ a b c d, ContDiffOn ℝ ∞ (fun z => H z a b c d) (slab s)) (a b c d : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => Bel.part (H z) (H z) a b c d) (slab s) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (contDiffOn_const.mul (h b i d j)).mul (h a i c j)
  exact (hP hF a b c d).add (hP hG a b c d)

/-- The current `J = -(Q(·,T,T,T))^♯`. -/
def belCurrent (z : ChartPoint) : ChartPoint :=
  -∑ a, (sign a * B.belArray z a 0 0 0) • B.e a z

theorem belCurrent_smooth : ContDiffOn ℝ ∞ B.belCurrent (slab s) :=
  (ContDiffOn.sum fun a _ => (contDiffOn_const.mul (B.belArray_smooth a 0 0 0)).smul
    (B.e_smooth a)).neg

theorem belCurrent_frame (hz : z ∈ slab s) (a : Fin 4) :
    B.metric z (B.belCurrent z) (B.e a z) = -B.belArray z a 0 0 0 := by
  have h (b : Fin 4) : B.metric z ((sign b * B.belArray z b 0 0 0) • B.e b z) (B.e a z) =
      if b = a then B.belArray z a 0 0 0 else 0 := by
    rw [map_smul,smul_apply,B.frame_pair hz,smul_eq_mul]
    split_ifs with h
    · subst h
      rw [mul_right_comm,Connection.sign_mul,one_mul]
    · exact mul_zero _
  rw [belCurrent,map_neg,neg_apply,map_sum,_root_.sum_apply,
    Finset.sum_congr rfl fun b _ => h b,Finset.sum_ite_eq' Finset.univ a,if_pos (Finset.mem_univ a)]

section Region

variable (hv : B.Vacuum) (hm : B.Maximal) (hn : ∀ z ∈ slab s, B.n z ≤ 2)

local notation "𝓡" => B.belRegion hv hm hn

theorem belRegion_O : (𝓡).O = openSlab s := openShape_O s

theorem region_curvature (hz : z ∈ openSlab s) :
    Bel.entries (B.frame z) ((𝓡).curvature z) = B.frameCurvature z := by
  have h := (𝓡).curvature_eq ((openShape_O s).ge hz) B.open_metric hz fun _ _ => rfl
  funext i j k l
  rw [Bel.entries_apply,Bel.value,h]
  exact B.open_curvature hz _ _ _ _

theorem region_bel (hz : z ∈ openSlab s) :
    Bel.entries (B.frame z) ((𝓡).bel z) = B.belArray z := by
  have hO : z ∈ (𝓡).O := (openShape_O s).ge hz
  have hb : Observer.LorentzFrame ((𝓡).flat hO).toLinearMap (B.frame z) 0 :=
    B.ortho z (openSlab_subset s hz)
  have hw := (𝓡).curvature_weyl hO
  rw [(𝓡).bel_eq hO,Bel.VacuumDivergence.Q_eq_bilinear hw hb,
    ← Bel.VacuumDivergence.Q_eq_bilinear hw hb (B.frame z).orientation,Bel.Q_frame _ hb,
    Bel.entries_leftDual hb rfl,B.region_curvature hv hm hn hz]
  rfl

theorem region_current (hz : z ∈ openSlab s) : (𝓡).current (𝓡).P z = B.belCurrent z := by
  have hz' := openSlab_subset s hz
  have hO : z ∈ (𝓡).O := (openShape_O s).ge hz
  refine (B.metric_invertible hz').injective
    (ContinuousLinearMap.coe_injective ((B.frame z).ext fun a => ?_))
  refine ((𝓡).current_pair hO _ _).trans (Eq.trans ?_ (B.belCurrent_frame hz' a).symm)
  have h : Bel.entries (B.frame z) ((𝓡).bel z) a 0 0 0 = B.belArray z a 0 0 0 := by
    rw [B.region_bel hv hm hn hz]
  rw [Bel.entries_apply,B.adapted z hz'] at h
  rw [(𝓡).P_apply]
  exact congrArg Neg.neg h

include hv hm hn

/-- The divergence of the current in the open slab. -/
theorem belCurrent_divergence (hz : z ∈ openSlab s) :
    B.product.currentDivergence B.belCurrent z =
      3 * (∑ i : Fin 3, B.belArray z i.succ 0 0 0 *
        fderivWithin ℝ (Real.log ∘ B.n) (slab s) z (B.e i.succ z)) +
      3 * ∑ i : Fin 3, ∑ j : Fin 3, B.belArray z i.succ j.succ 0 0 * B.kk i j z := by
  have hz' := openSlab_subset s hz
  have hO : z ∈ (𝓡).O := (openShape_O s).ge hz
  have h₁ : B.product.currentDivergence B.belCurrent z =
      (𝓡).Divergence ((𝓡).current (𝓡).P) z := by
    rw [(𝓡).divergence_basis (B.frame z),AngularGeometry.NormalSlab.currentDivergence,
      Chart.traceL_eq_sum _ (B.frame z)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [B.product_cov]
    have hD : Bel.Region.D (𝓡).O (𝓡).g ((𝓡).current (𝓡).P) z (B.frame z a) =
        B.derivative B.belCurrent z (B.frame z a) := by
      rw [← B.open_derivative hz,belRegion_O,Bel.Region.D,Bel.Region.D,
        fderivWithin_congr (fun w hw => B.region_current hv hm hn hw)
          (B.region_current hv hm hn hz),B.region_current hv hm hn hz]
      rfl
    rw [hD]
  have h₂ := (𝓡).vacuum_current hO (B.frame z) (B.ortho z hz') (B.adapted z hz')
  rw [h₁,h₂,B.region_bel hv hm hn hz]
  congr 1
  · refine congrArg (3 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [belRegion_O,within_open hz]
    rfl
  · refine congrArg (3 * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    refine congrArg (B.belArray z i.succ j.succ 0 0 * ·) ?_
    rw [Bel.Region.k,belRegion_O,Bel.Region.second]
    refine (congrArg (fun v => -B.metric z v (B.frame z j.succ))
      (B.open_derivative hz _ _)).trans ?_
    conv_lhs => rw [B.frame_succ hz' i,B.frame_succ hz' j]
    rfl

end Region
end Framed
end Curvature.Optical.Lapse

import Curvature.Geometry.NormalLapse.Slab
import Curvature.Harmonic.SmallCarrier.Model
import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Measure.Coarea.SlabDivergence.Flat
import Curvature.Optical.ReferenceCut.Labels
import Curvature.Terminal.ShiftedMetric.Product

/-!
# The product of a clock interval with a label manifold

For `st:fd198-1:attach-collar`. The product `K × N` of an interval, with its included ends,
and a three-manifold carries the real time `(v,p) ↦ v`. Its levels are the full fibres with the
charts of `N`. For a Lorentzian metric with timelike clock it is a temporal space. The inclusion
of the product over a smaller interval is smooth with local extensions and invertible differential.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Harmonic.SmallCarrier (inducedCharts inducedDiffeomorph inducedManifold)
open ShiftedMetric (dv dv_invertible dv_timeVector model timeVector val_smooth)
open Temporal (Leaf Space inclusion)
open Time (halfModel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

variable {A K : Time.Domain} {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

theorem chart_apply (a z : K × N) :
    extChartAt model a z = (extChartAt halfModel a.1 z.1,extChartAt S₃ a.2 z.2) := by
  rw [extChartAt_prod]
  rfl

theorem chart_source (a z : K × N) : z ∈ (extChartAt model a).source ↔
    z.1 ∈ (extChartAt halfModel a.1).source ∧ z.2 ∈ (extChartAt S₃ a.2).source := by
  rw [extChartAt_prod]
  rfl

/-- Real time on the product. -/
def clock (K : Time.Domain) (N : Type*) (z : K × N) : ℝ := z.1.val

/-- The inclusion of the product over a smaller interval. -/
def inc (N : Type*) (h : A.carrier ⊆ K.carrier) : A × N → K × N := Prod.map (A.inclusion h) id

omit [TopologicalSpace N] [ChartedSpace X N] in
theorem clock_inc (h : A.carrier ⊆ K.carrier) : clock K N ∘ inc N h = clock A N := rfl

section Inclusion

variable (h : A.carrier ⊆ K.carrier)

/-- The inclusion preserves the differential of real time. -/
theorem dv_inclusion (s : A) (c : TangentSpace halfModel s) :
    dv (A.inclusion h s) (mfderiv halfModel halfModel (A.inclusion h) s c) = dv s c :=
  (mfderiv_comp_apply s ((val_smooth (J := K)).mdifferentiable (by simp) (A.inclusion h s))
    ((A.inclusion_smooth h).mdifferentiable (by simp) s) c).symm

theorem inclusion_invertible (s : A) :
    (mfderiv halfModel halfModel (A.inclusion h) s).IsInvertible := by
  obtain ⟨L,hL⟩ := dv_invertible (A.inclusion h s)
  obtain ⟨M,hM⟩ := dv_invertible s
  refine ⟨M.trans L.symm,ContinuousLinearMap.ext fun c => L.injective ?_⟩
  have hd := dv_inclusion h s c
  rw [← hL,← hM] at hd
  exact (L.apply_symm_apply _).trans hd.symm

theorem inc_smooth : ContMDiff model model ∞ (inc N h) := A.product_inclusion h

theorem inc_deriv (z : A × N) (c : TangentSpace halfModel z.1) (u : TangentSpace S₃ z.2) :
    mfderiv model model (inc N h) z (c,u) =
      (mfderiv halfModel halfModel (A.inclusion h) z.1 c,u) := by
  have hd := mfderiv_prodMap (I := halfModel) (I' := S₃) (J := halfModel) (J' := S₃) (p := z)
    ((A.inclusion_smooth h).mdifferentiable (by simp) z.1) (mdifferentiableAt_id (x := z.2))
  rw [mfderiv_id] at hd
  exact DFunLike.congr_fun hd (c,u)

theorem inc_invertible (z : A × N) : (mfderiv model model (inc N h) z).IsInvertible := by
  obtain ⟨L,hL⟩ := inclusion_invertible h z.1
  refine ⟨L.prodCongr (ContinuousLinearEquiv.refl ℝ X),ContinuousLinearMap.ext fun w => ?_⟩
  refine Eq.trans ?_ (inc_deriv h z w.1 w.2).symm
  rw [← hL]
  rfl

variable [IsManifold S₃ ∞ N]

theorem inc_extensions : HasChartExtensions model model (inc N h) := by
  intro p a b ha hb
  rw [chart_source] at ha hb
  obtain ⟨f,U,R⟩ := A.inclusion_extensions h p.1 a.1 b.1 ha.1 hb.1
  obtain ⟨k,V,T⟩ := chartExtensions_of_smooth (contMDiff_id (M := N) (I := S₃) (n := ∞))
    p.2 a.2 b.2 ha.2 hb.2
  refine ⟨Prod.map f k,U ×ˢ V,R.isOpen.prod T.isOpen,?_,R.smooth.prodMap T.smooth,?_,?_⟩
  · rw [chart_apply]
    exact ⟨R.mem,T.mem⟩
  · intro z hz hU
    rw [chart_source] at hz ⊢
    rw [chart_apply] at hU
    exact ⟨R.mapsTo _ hz.1 hU.1,T.mapsTo _ hz.2 hU.2⟩
  · intro z hz hU
    rw [chart_source] at hz
    rw [chart_apply] at hU
    rw [chart_apply,chart_apply]
    exact Prod.ext (R.agrees _ hz.1 hU.1) (T.agrees _ hz.2 hU.2)

/-- The chart changes of the product extend smoothly over the included ends. -/
theorem transitions : HasChartExtensions model model (id : K × N → K × N) :=
  inc_extensions (A := K) Subset.rfl

end Inclusion

theorem clock_smooth : SmoothScalar model (clock K N) := by
  intro p a hp
  rw [chart_source] at hp
  refine ⟨fun y => (K.preferred a.1).out y.1,univ,isOpen_univ,mem_univ _,
    ((K.preferred a.1).out_smooth.comp contDiff_fst).contDiffOn,fun z hz _ => ?_⟩
  rw [chart_source] at hz
  rw [chart_apply]
  exact ShiftedMetric.out_chart hz.1

theorem clock_deriv (z : K × N) (w : TangentSpace model z) :
    mvfderiv model (clock K N) z w = dv z.1 w.1 := by
  have hd := mfderiv_comp_apply z ((val_smooth (J := K)).mdifferentiable (by simp) z.1)
    (mdifferentiableAt_fst (I := halfModel) (I' := S₃)) w
  rw [mfderiv_fst] at hd
  exact hd

section Leaves

variable (K N)

/-- The label of a point of a level. -/
def leafHomeo (s : K) : Leaf K (clock K N) s ≃ₜ N where
  toFun q := q.val.2
  invFun x := ⟨(s,x),rfl⟩
  left_inv q := Subtype.ext (Prod.ext (Subtype.ext q.property.symm) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- The levels carry the charts of the label manifold. -/
@[implicit_reducible] def leafCharts (s : K) : ChartedSpace X (Leaf K (clock K N) s) :=
  inducedCharts (leafHomeo K N s)

attribute [local instance] leafCharts

variable [IsManifold S₃ ∞ N]

theorem leafManifold (s : K) : IsManifold S₃ ∞ (Leaf K (clock K N) s) :=
  inducedManifold (leafHomeo K N s)

attribute [local instance] leafManifold

/-- The label map of a level as a diffeomorphism. -/
def leafDiffeo (s : K) : Leaf K (clock K N) s ≃ₘ^∞⟮S₃,S₃⟯ N := inducedDiffeomorph (leafHomeo K N s)

omit [IsManifold S₃ ∞ N] in
variable {K N} in
/-- The fibre over a time. -/
def slice (s : K) (x : N) : K × N := (s,x)

variable {K N}

theorem leafDiffeo_symm_val (s : K) (x : N) : ((leafDiffeo K N s).symm x).val = slice s x := rfl

omit [IsManifold S₃ ∞ N] in
theorem slice_smooth (s : K) : ContMDiff S₃ model ∞ (slice s : N → K × N) :=
  contMDiff_const.prodMk contMDiff_id

omit [IsManifold S₃ ∞ N] in
theorem slice_deriv (s : K) (x : N) (u : TangentSpace S₃ x) :
    mfderiv S₃ model (slice s : N → K × N) x u = ((0 : TangentSpace halfModel s),u) := by
  have hd := mfderiv_prodMk (I := S₃) (I' := halfModel) (I'' := S₃)
    (mdifferentiableAt_const (c := s) (x := x)) (mdifferentiableAt_id (x := x))
  rw [mfderiv_const,mfderiv_id] at hd
  exact DFunLike.congr_fun hd u

omit [IsManifold S₃ ∞ N] in
theorem slice_injective (s : K) (x : N) :
    Function.Injective (mfderiv S₃ model (slice s : N → K × N) x) := by
  intro u w he
  rw [slice_deriv,slice_deriv] at he
  exact congrArg Prod.snd he

theorem inclusion_eq (s : K) :
    inclusion K (clock K N) s = slice s ∘ leafDiffeo K N s :=
  funext fun q => Prod.ext (Subtype.ext q.property) rfl

theorem interior_iff [T2Space N] [SecondCountableTopology N] (z : K × N) :
    model.IsInteriorPoint z ↔ clock K N z ∈ interior K.carrier := by
  have hb := (K.interval_product (E := X) (M := N)).2.2.2
  have hq : model.IsBoundaryPoint z ↔ z.1.val ∈ K.ends := by
    change z ∈ model.boundary (K × N) ↔ _
    rw [hb]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,hq,K.ends_iff,
    ← K.mem_lowerEnd_iff,← K.mem_upperEnd_iff,not_or]
  exact (K.interior_iff z.1).symm

variable [T2Space N] [SecondCountableTopology N] [Nonempty N] {G : BilinearField model (K × N)}

/-- A Lorentzian metric with timelike real time makes the product a temporal space. -/
theorem space (hG : IsLorentzian model G) (ht : ∀ z, clockSquare model G (clock K N) z < 0) :
    Space model G K (clock K N) := by
  have hs (s : K) : ContMDiff S₃ model ∞ (inclusion K (clock K N) s) :=
    inclusion_eq (N := N) s ▸ (slice_smooth s).comp (leafDiffeo K N s).contMDiff
  have H : Coarea.TemporalSlab (V := X) model G K (clock K N) (Leaf K (clock K N))
      (inclusion K (clock K N)) := by
    refine ⟨?_,finrank_euclideanSpace_fin,hG,
      (Coarea.scalar_contMDiff clock_smooth).of_le (by simp),ht,fun z => z.1.property,interior_iff,
      fun _ => Subtype.range_val,fun _ => Topology.IsEmbedding.subtypeVal,hs,fun s q => ?_⟩
    · rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
    · rw [inclusion_eq,mfderiv_comp q ((slice_smooth s).mdifferentiable (by simp) _)
        ((leafDiffeo K N s).contMDiff.mdifferentiable (by simp) q)]
      exact (slice_injective s _).comp
        ((leafDiffeo K N s).mfderivToContinuousLinearEquiv (by simp) q).injective
  refine ⟨H,?_,transitions,fun s q => ?_⟩
  · ext r
    refine ⟨by rintro ⟨z,rfl⟩; exact z.1.property,fun hr => ?_⟩
    exact ⟨(⟨r,hr⟩,Classical.arbitrary N),rfl⟩
  · obtain ⟨c,χ,hχ,-,hc,he⟩ := H.flatten transitions s q
    exact ⟨c,χ,hχ,hc,he⟩

end Leaves

end Curvature.Terminal.Collar

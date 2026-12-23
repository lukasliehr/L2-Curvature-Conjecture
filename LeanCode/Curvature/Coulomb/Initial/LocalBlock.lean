import Curvature.Bel.Region.Extension
import Curvature.Connection.Temporal.VacuumChart
import Curvature.Coulomb.Data.LeafSplitting
import Curvature.Geometry.LapseEquation.Evolution
import Curvature.Geometry.NormalLapse.Extension

/-!
# Normal blocks near the points of a closed slab

For `st:fd038-2:geometry`. The coefficients n and h of a product metric are smooth up to the time
faces, so near each point of the closed slab they have smooth extensions which give an open normal
block. The lapse, the second form, the vacuum equation and all derivatives of the slab at its own
points are the ones of this block, so the identities of the block hold on the time faces.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form curvatureValue)
open Connection.Temporal (shape shape_apply shapeTrace entriesL)
open NormalFoliation (slice k time)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {J : Time.Domain} {P : SlabMetric J} {w : Event} {U : Set Event} {n : Event → ℝ}
    {h : Event → Form X}

/-- The metric `-n²dt² + h`. -/
abbrev blockMetric (n : Event → ℝ) (h : Event → Form X) (y : Event) : Form Event :=
  ClosedData.productForm (n y) (h y)

/-- An open normal block whose coefficients agree with those of the product metric on the slab. -/
structure LocalBlock (P : SlabMetric J) (U : Set Event) (n : Event → ℝ) (h : Event → Form X) :
    Prop where
  block : NormalFoliation.Block U n h (blockMetric n h)
  lapse : EqOn n P.n (P.slab ∩ U)
  spatial : EqOn h P.h (P.slab ∩ U)

/-- Every point of the closed slab lies in such a block. -/
theorem exists_localBlock (hz : w ∈ P.slab) : ∃ U n h, LocalBlock P U n h ∧ w ∈ U := by
  obtain ⟨O,f,ho,hO,hf,he⟩ := (P.smooth_n w hz).open_extension
  obtain ⟨O',F,ho',hO',hF,he'⟩ := (P.smooth_h w hz).open_extension
  let G : Event → Form X := fun y => (1/2:ℝ) • (F y + (F y).flip)
  have hG : ContDiffOn ℝ ∞ G O' :=
    (hF.add ((Chart.flipOp (E := X) (F := ℝ)).contDiff.comp_contDiffOn hF)).const_smul (1/2:ℝ)
  have ha (y : Event) (u v : X) : G y u v = 1/2 * (F y u v + F y v u) := rfl
  have hs (y : Event) (u v : X) : G y u v = G y v u := by rw [ha,ha,add_comm (F y u v)]
  have hh : EqOn G P.h (P.slab ∩ O') := fun y hy => by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    rw [ha,he' hy,P.h_symm hy.1 v u]
    ring
  obtain ⟨W,hW,hw,hz'⟩ := mem_nhds_iff.mp (inter_mem (inter_mem (ho.mem_nhds hO)
    (ho'.mem_nhds hO')) (inter_mem
      (NormalLapse.positive_near ho' hO' hG.continuousOn (fun y _ => hs y) fun v hv => by
        rw [hh ⟨hz,hO'⟩]
        exact P.h_pos hz v hv)
      ((hf.continuousOn.continuousAt (ho.mem_nhds hO)).eventually (lt_mem_nhds (by
        rw [he ⟨hz,hO⟩]
        exact P.n_pos hz : 0 < f w)))))
  have hn : ContDiffOn ℝ ∞ f W := hf.mono fun _ hy => (hW hy).1.1
  have hg : ContDiffOn ℝ ∞ G W := hG.mono fun _ hy => (hW hy).1.2
  refine ⟨W,f,G,⟨⟨⟨hw,ClosedData.productForm_smooth hn hg,fun y _ u v => ?_,
    fun y hy => ClosedData.productForm_invertible (hW hy).2.2 (hW hy).2.1.2⟩,hn,
    fun _ hy => (hW hy).2.2,hg,fun _ hy => (hW hy).2.1.2,
    fun _ _ _ _ => ClosedData.productForm_apply _ _ _ _⟩,
    fun _ hy => he ⟨hy.1,(hW hy.2).1.1⟩,fun _ hy => hh ⟨hy.1,(hW hy.2).1.2⟩⟩,hz'⟩
  rw [ClosedData.productForm_apply,ClosedData.productForm_apply,hs y]
  ring

namespace LocalBlock

variable (B : LocalBlock P U n h)
include B

theorem germ (hw : w ∈ U) : SlabMetric.Germ P w (blockMetric n h) U where
  mem := hw
  metric := B.block.ambient
  agrees y hy := by
    change ClosedData.productForm (n y) (h y) = ClosedData.productForm (P.n y) (P.h y)
    rw [B.lapse hy,B.spatial hy]

/-- The derivative within the slab is the derivative of a smooth extension. -/
theorem derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Event → F}
    (hg : ContDiffOn ℝ ∞ g U) (he : EqOn g f (P.slab ∩ U)) (hw : w ∈ P.slab ∩ U) :
    fderivWithin ℝ f P.slab w = fderiv ℝ g w :=
  Bel.ChartSmooth.derivative_eq P.unique B.block.isOpen hg he hw.1 hw.2

/-- The slab contains whole leaves, so a slice of an extension is the slice of the field. -/
theorem slice_near {F : Type*} {f g : Event → F} (he : EqOn g f (P.slab ∩ U))
    (hw : w ∈ P.slab ∩ U) : slice g w.1 =ᶠ[𝓝 w.2] fun y => f (w.1,y) := by
  have hc : Continuous fun y : X => (w.1,y) := by fun_prop
  filter_upwards [(B.block.isOpen.preimage hc).mem_nhds hw.2] with y hy
  exact he ⟨⟨hw.1.1,mem_univ _⟩,hy⟩

theorem normal_eq : EqOn (NormalFoliation.normal n) P.T (P.slab ∩ U) := fun y hy => by
  change (n y)⁻¹ • ((1:ℝ),(0:X)) = ((P.n y)⁻¹,0)
  rw [B.lapse hy]
  simp

theorem second_eq : EqOn (k n (blockMetric n h)) (shape P) (P.slab ∩ U) := fun w hw => by
  have hG := B.germ hw.2
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [NormalFoliation.k_apply,NormalFoliation.normalD_apply,shape_apply,P.cov_apply,
    B.derivative B.block.normal_smooth B.normal_eq hw,hG.christoffel_eq hw,B.normal_eq hw,
    hG.agrees hw]
  rfl

omit B in
theorem gram_entries (M : Form X) :
    Chart.gram M (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = entriesL M := by
  ext i j
  rw [Chart.gram_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply]
  rfl

theorem mean_eq : EqOn (NormalFoliation.mean h (k n (blockMetric n h))) (shapeTrace P)
    (P.slab ∩ U) := fun w hw => by
  rw [B.block.mean_coordinates hw.2 (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,gram_entries,
    B.spatial hw,B.second_eq hw]
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  rfl

/-- The curvature of the slab is the one of the block. -/
theorem curvature_eq (q : J × X) (hw : incl q ∈ U) (u v x y : TangentSpace A q) :
    P.lorentzian.toSmoothMetric.four q u v x y =
      curvatureValue (blockMetric n h) (incl q) (dι q u) (dι q v) (dι q x) (dι q y) := by
  have hs : incl q ∈ P.slab ∩ U := ⟨incl_mem q,hw⟩
  rw [SlabMetric.four,curvatureValue,(B.germ hw).curvature_eq hs,(B.germ hw).agrees hs]

/-- The vacuum equation holds in the block at the points of the slab. -/
theorem ricci_zero (hv : P.lorentzian.toSmoothMetric.Vacuum) (hw : w ∈ P.slab ∩ U) :
    Chart.ricci (blockMetric n h) w = 0 := by
  obtain ⟨q,rfl⟩ : ∃ q : J × X, incl q = w := ⟨(⟨w.1,hw.1.1⟩,w.2),rfl⟩
  obtain ⟨b,ε,hε,hb⟩ := P.lorentzian.toSmoothMetric.exists_metric_frame q
  obtain ⟨e,he⟩ := incl_invertible q
  have hd (v : TangentSpace A q) : e.toLinearEquiv v = dι q v := DFunLike.congr_fun he v
  have hc (i j) : blockMetric n h (incl q) (b.map e.toLinearEquiv i) (b.map e.toLinearEquiv j) =
      if i = j then ε i else 0 := by
    rw [Basis.map_apply,Basis.map_apply,hd,hd,(B.germ hw.2).agrees hw,← SlabMetric.field_apply]
    exact hb i j
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u,rfl⟩ := e.toLinearEquiv.surjective u
  obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective v
  rw [B.block.ambient.ricci_signed hw.2 hε hc]
  have hr := (P.lorentzian.toSmoothMetric.signed_traces hε hb).1 u v
  rw [SmoothMetric.ricciValue,hv q] at hr
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hr.symm
  rw [B.curvature_eq q hw.2,Basis.map_apply,hd,hd,hd]

end LocalBlock

end Curvature.Coulomb.Initial

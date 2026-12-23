import Curvature.Optical.Massive.Products
import Curvature.Optical.MassiveShear.Endpoint.Band
import Curvature.Optical.MassiveShear.Split

/-!
# The frequency bands of the source

For `st:fd116-2:endpoint`. The bound of `ℬ⁰(d_Pτ)` in the preparation includes that `d_Pτ` is in
the area `L²` of every cut. By the comparison of the heat blocks with the Fourier blocks its band
norms in the parallel frame are summable, uniformly over the cuts. The components of `F_τ` are a
constant linear image of those of `d_Pτ`, hence the same is true for `F_τ`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (Area W₂ Covector stf block₂ Admissible Xq realX)
open Massive.Graph (read)
open PhaseSlab (tau)
open Sharp (X Cutoff project realProject)
open Sharp.Frame (ListSpace)
open Sobolev (L2Class)

attribute [local instance] InnerProductSpace.complexToReal

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-- The covector `d_Pτ` as a covariant tensor field of rank one. -/
def Geometry.expansionGradient {S : ℝ} (G : Geometry S) (θ : Sphere) (p : ℝ × Space) :
    (ℝ × Space) [×1]→L[ℝ] ℝ :=
  AngularGeometry.one (G.phase.gradP θ (fun q => tau G.phase q θ) p)

section Image

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {R : V → W}

/-- A real linear contraction into a complex space, given by its algebraic rules. -/
structure Contraction (R : V → W) : Prop where
  add : ∀ a b, R (a + b) = R a + R b
  smul : ∀ (c : ℝ) a, R (c • a) = (c : ℂ) • R a
  norm : ∀ a, ‖R a‖ ≤ ‖a‖

namespace Contraction

variable (H : Contraction R)

/-- The continuous linear map. -/
def map : V →L[ℝ] W := LinearMap.mkContinuous {
  toFun := R
  map_add' := H.add
  map_smul' := H.smul } 1 fun a => (H.norm a).trans_eq (one_mul _).symm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [CompleteSpace W] in
include H in
theorem square (a : L2Class 2 V) : MemLp (fun y => R (a y)) 2 volume :=
  H.map.comp_memLp a

include H in
/-- The image of a list has smaller frequency bands. -/
theorem band (χ : Cutoff) {a : L2Class 2 V} {z : L2Class 2 W}
    (hz : ⇑z =ᵐ[volume] fun y => R (a y)) (j : ℕ) :
    ‖project χ j z‖ₑ ≤ ‖realProject χ j a‖ₑ := by
  have h₁ : z = H.map.compLpL 2 volume a :=
    Lp.ext (hz.trans (H.map.coeFn_compLpL a).symm)
  have h₂ : ‖H.map‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  rw [Massive.Arrays.project_realification,h₁]
  refine enorm_le_iff_norm_le.mpr ((Massive.Arrays.project_map_norm χ H.map j a).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _) h₂

end Contraction
end Image

/-- The components of `F_τ` from those of `d_Pτ`. -/
def sourceMap (l : ListSpace 1) : W₂ := WithLp.toLp 2 ((0 : stf ℂ),
  (WithLp.toLp 2 fun i => (((√2)⁻¹ * l ![i] : ℝ) : ℂ) : Covector))

theorem sourceMap_contraction : Contraction sourceMap where
  add a b := by
    refine (WithLp.ofLp_injective 2) (Prod.ext (add_zero (0 : stf ℂ)).symm ?_)
    refine PiLp.ext fun i => ?_
    change (((√2)⁻¹ * (a ![i] + b ![i]) : ℝ) : ℂ) =
      (((√2)⁻¹ * a ![i] : ℝ) : ℂ) + (((√2)⁻¹ * b ![i] : ℝ) : ℂ)
    push_cast
    ring
  smul c a := by
    refine (WithLp.ofLp_injective 2) (Prod.ext (smul_zero (c : ℂ)).symm ?_)
    refine PiLp.ext fun i => ?_
    change (((√2)⁻¹ * (c * a ![i]) : ℝ) : ℂ) = (c : ℂ) * (((√2)⁻¹ * a ![i] : ℝ) : ℂ)
    push_cast
    ring
  norm a := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change ‖(0 : stf ℂ)‖^2 + ∑ i, ‖(((√2)⁻¹ * a ![i] : ℝ) : ℂ)‖^2 ≤ ∑ w, ‖a w‖^2
    have h₁ (i : Fin 2) : ‖(((√2)⁻¹ * a ![i] : ℝ) : ℂ)‖^2 ≤ ‖a ![i]‖^2 := by
      rw [Complex.norm_real,norm_mul,mul_pow,norm_inv,Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow,Real.sq_sqrt two_pos.le]
      exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
    have h₂ : ∑ w, ‖a w‖^2 = ∑ i : Fin 2, ‖a ![i]‖^2 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun w => ?_
      have h₃ : w = ![Equiv.funUnique (Fin 1) (Fin 2) w] := funext fun k => by
        rw [Subsingleton.elim k 0]
        rfl
      exact congrArg (fun w => ‖a w‖^2) h₃
    rw [h₂,norm_zero,zero_pow two_ne_zero,zero_add]
    exact Finset.sum_le_sum fun i _ => h₁ i

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere)

theorem source_eq (z : ℝ × X) :
    D.source v θ z = sourceMap ((D.face v θ).comp (D.expansionGradient θ) z) := by
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · refine Subtype.ext ?_
    change Massive.stfProject ℂ (WithLp.toLp 2 fun w => (((D.face v θ).comp
      (0 : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) z w : ℝ) : ℂ)) = 0
    have he : (WithLp.toLp 2 fun w => (((D.face v θ).comp
        (0 : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ) z w : ℝ) : ℂ)) =
        (0 : Hodge.Components ℂ 2) := PiLp.ext fun w => by
      change (((0 : (ℝ × Space) [×2]→L[ℝ] ℝ) fun i => (D.face v θ).E z (w i) : ℝ) : ℂ) = 0
      rw [zero_apply,Complex.ofReal_zero]
    rw [he,map_zero]
  · refine PiLp.ext fun i => ?_
    change (D.face v θ).covectorPart (fun p => AngularGeometry.one (D.sourceForm p θ)) z i =
      (((√2)⁻¹ * (D.face v θ).comp (D.expansionGradient θ) z ![i] : ℝ) : ℂ)
    rw [Face.covectorPart_apply]
    rfl

/-- The constant of the band sum of `d_Pτ`. -/
def _root_.Curvature.Optical.MassiveShear.expansionCost (K : ℝ) (prof : Heat.Profiles) : ℝ :=
  Massive.heatCost K 1 prof * K

/-- The list of `d_Pτ` in the parallel frame has square integrable slices whose band norms are
summable, with one bound for all cuts. -/
theorem expansion_bands (χ : Cutoff) : ∃ a : Time S → L2Class 2 (ListSpace 1),
    (∀ t : Time S, ⇑(a t) =ᵐ[volume] fun y =>
      (D.face v θ).comp (D.expansionGradient θ) (t.val,y)) ∧
    ∀ t, ∑' j, ‖realProject χ j (a t)‖ₑ ≤ ENNReal.ofReal (expansionCost K prof * η) := by
  let F := D.face v θ
  have hb := D.bounds v θ
  let Q := F.family hb.slices hb.small
  let f := F.list (D.expansionGradient θ)
  have h₁ : Q.Y prof .sup f ≤ ENNReal.ofReal (K*η) := le_trans le_add_self hb.sharp
  have h₂ : Admissible .sup f (Fourier.ProductL2.slice volume f) :=
    Q.Y_admissible prof (h₁.trans_lt ENNReal.ofReal_lt_top).ne
  have hc : 0 < Massive.heatCost K 1 prof := zero_lt_one.trans_le (Massive.heatCost_one _ _ _)
  refine ⟨Fourier.ProductL2.slice volume f,h₂.sup rfl,fun t => ?_⟩
  have h₃ := (Q.heat_comparison prof χ h₂).1.trans h₁
  rw [Massive.Xq_eq χ h₂] at h₃
  have h₄ : realX χ .sup (Fourier.ProductL2.slice volume f) ≤
      ENNReal.ofReal (Massive.heatCost K 1 prof) * ENNReal.ofReal (K*η) := by
    refine (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp h₃
  rw [← ENNReal.ofReal_mul hc.le,← mul_assoc] at h₄
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) h₄
  exact le_iSup (fun t => ‖realProject χ j (Fourier.ProductL2.slice volume f t)‖ₑ) t

/-- The source is in the area `L²` of every cut, from the bound of `ℬ⁰(d_Pτ)` alone. -/
theorem source_square (t : Time S) :
    MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area := by
  obtain ⟨χ,-⟩ := Sharp.cutoff_exists
  obtain ⟨a,ha,-⟩ := D.expansion_bands v θ χ
  refine (D.plane v θ t).plane.memLp_iff.mpr ?_
  refine (sourceMap_contraction.square (a t)).ae_eq ((ha t).mono fun y hy => ?_)
  exact (congrArg sourceMap hy).trans (D.source_eq v θ (t.val,y)).symm

/-- The band norms of the source `F_τ` are summable, with one bound for all cuts. -/
theorem source_bands (χ : Cutoff) (t : Time S) :
    ∑' j, ‖project χ j (read (D.plane v θ t) (D.sourceClass v θ t))‖ₑ ≤
      ENNReal.ofReal (expansionCost K prof * η) := by
  obtain ⟨a,ha,hb⟩ := D.expansion_bands v θ χ
  have h₁ : ⇑(read (D.plane v θ t) (D.sourceClass v θ t)) =ᵐ[volume]
      fun y => sourceMap (a t y) := by
    have h₂ := (D.plane v θ t).plane.ae_iff.mp (D.sourceClass_ae v θ (D.source_square v θ t))
    filter_upwards [Massive.Graph.read_ae (D.plane v θ t) (D.sourceClass v θ t),h₂,ha t]
      with y hy hy' hy''
    exact hy.trans (hy'.trans ((D.source_eq v θ (t.val,y)).trans (congrArg sourceMap hy''.symm)))
  exact (ENNReal.tsum_le_tsum (sourceMap_contraction.band χ h₁)).trans (hb t)

end Prepared
end Curvature.Optical.MassiveShear

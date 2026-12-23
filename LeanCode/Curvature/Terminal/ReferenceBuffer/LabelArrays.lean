import Curvature.Coulomb.InitialFrame.ReferenceInitial
import Curvature.LowReference.Development.Basic
import Curvature.Optical.Lapse.Potential.Tests
import Curvature.Strategy.NormalGraph.LabelFields
import Curvature.Terminal.PotentialAgreement
import Curvature.Terminal.TemporalInput

/-!
# The initial sum in the labels

Step 3 of the proof of Theorem `st:a20-reference-buffer:main`, the arrays. The spatial fields of a
framed product form a slab frame, and the connection setting of this slab frame is the setting of
the product. In normal labels every array of the slab is an array of the product with the same
length, and the slice norm at time zero is the norm for `ρ(0) dx`. So the eleven leaf norms of
Proposition `st:preliminaries:reference-initial:bounds` are the terms of `N_init`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Bel (ChartPoint)
open Connection.Temporal (SlabFrame VacuumChart shapeTrace slab_chart)
open Coulomb.Initial (leafGram startTime)
open Coulomb.Initial.TemporalBound (curvEntries)
open Coulomb.InitialFrame (initialOutput)
open Elliptic.ReferenceChart (leafNorm)
open Harmonic (X)
open LowReference (arrayField)
open LowReference.Selected (initialSum)
open Optical
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (setting_conn setting_derivArray setting_spatialEntries
  setting_temporalEntries setting_timeArray)
open Optical.Lapse.Labels (framed)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Strategy (Slab)

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Setting

variable {a : ℝ} (B : Framed a)

/-- The spatial fields of a framed product are a smooth orthonormal frame of the slices. -/
theorem spatial_slab : SlabFrame B.slabMetric (spatialFrame B) where
  smooth i := slab_chart.mpr ((LowReference.smooth_iff B.length).mpr (B.e_snd_smooth i))
  orthonormal _ hp i j := B.spatial_ortho hp i j

/-- The connection setting of the slab frame is the setting of the product. -/
theorem setting_framed (h : SlabFrame B.slabMetric (spatialFrame B)) (hm : B.Maximal)
    (hm' : ∀ p ∈ B.slabMetric.slab, shapeTrace B.slabMetric p = 0) :
    h.setting hm' = Framed.setting hm := by
  have hf : h.basis = B.fieldFrame := by
    refine funext fun q => Basis.eq_of_apply_eq fun i => (incl_invertible q).injective ?_
    refine Eq.trans ?_ (Framed.dι_frame q i).symm
    refine Fin.cases ?_ (fun j => ?_) i
    · refine (congrArg (dι q) (h.basis_zero q)).trans ((B.slabMetric.normal_eq q).trans ?_)
      exact (B.adapted _ (incl_mem q)).symm
    · refine (congrArg (dι q) (h.basis_succ q j)).trans ((Coulomb.Leaf.dι_lift _ q).trans ?_)
      exact Prod.ext (B.spatial_time (incl_mem q) j).symm rfl
  unfold SlabFrame.setting Framed.setting
  congr 1

end Setting

section Arrays

universe u

variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {ι κ : Type*} {U : ι → S.M → ℝ} {W : ι → ChartPoint → ℝ}

/-- `W` is the array `U` of the slab in the labels F. -/
def LabelArray (F : ℝ × X → S.M) (U : ι → S.M → ℝ) (W : ι → ChartPoint → ℝ) : Prop :=
  ∀ a, ∀ z ∈ slab S.τ, W a z = U a (F z)

variable {S} {P}

theorem LabelArray.grad (h : LabelArray S F U W) (hU : ∀ a, SmoothScalar A₄ (U a)) :
    LabelArray S F (S.grad U) ((framed P S.setting).d W) :=
  fun a _ hz => Optical.Lapse.Labels.D_push (P := P) (hU a.2) (h a.2) hz a.1.succ

theorem LabelArray.time (h : LabelArray S F U W) (hU : ∀ a, SmoothScalar A₄ (U a)) :
    LabelArray S F (S.time U) ((framed P S.setting).dt W) := fun a z hz => by
  refine Eq.trans ?_ (Optical.Lapse.Labels.D_push (P := P) (C := S.setting) (hU a) (h a) hz 0)
  exact congrArg (fderivWithin ℝ (W a) (slab S.τ) z) ((framed P S.setting).e_zero hz).symm

theorem curvature_array : LabelArray S F S.R (framed P S.setting).R :=
  fun a _ hz => Optical.Lapse.Labels.R_push (P := P) (C := S.setting) hz a

theorem spatial_array : LabelArray S F S.A (framed P S.setting).pairs :=
  fun _ _ hz => Optical.Lapse.Labels.conn_push (P := P) (C := S.setting) hz _ _ _

theorem temporal_array : LabelArray S F S.A₀ (framed P S.setting).pairs₀ :=
  fun _ _ hz => Optical.Lapse.Labels.conn_push (P := P) (C := S.setting) hz _ _ _

/-- The slice norm at time zero of the length of an array. The array in the labels may carry its
indices in another order. -/
theorem LabelArray.slice [Fintype ι] [Fintype κ] (h : LabelArray S F U W) (e : κ ≃ ι) (q : ℝ≥0∞) :
    leafNorm (leafGram (framed P S.setting).slabMetric 0) q
      (fun x : X => arrayField (fun k => W (e k)) (0,x)) = S.slice q (S.len U) 0 := by
  have h₀ : (0:ℝ) ∈ Icc 0 S.τ := left_mem_Icc.mpr S.positive.le
  refine Eq.trans ?_ (Strategy.NormalGraph.framed_slice S P q (S.len U) S.zero)
  refine (eLpNorm_norm _).symm.trans ?_
  refine congrArg (fun f => eLpNorm f q ((framed P S.setting).leaf 0)) (funext fun x => ?_)
  have hz : ((0:ℝ),x) ∈ slab S.τ := ⟨h₀,mem_univ _⟩
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun k _ => ?_).trans
    (e.sum_comp fun a => U a (F (0,x)) ^ 2))
  rw [LowReference.arrayField_apply,Real.norm_eq_abs,sq_abs,h (e k) _ hz]

end Arrays

section Sum

universe u

/-- The curvature matrices of the setting have the lowered entries of the curvature array. -/
theorem setting_curvEntries {a : ℝ} {B : Framed a} {hm : B.Maximal} (q : B.times × X) :
    curvEntries (Framed.setting hm) q = arrayField B.R (incl q) := by
  refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
  refine ((Framed.setting hm).four_eq_F k.1 k.2.1 k.2.2.1 k.2.2.2 q).symm.trans ?_
  refine (Framed.field_four q _ _ _ _).trans ?_
  rw [Framed.dι_e,Framed.dι_e,Framed.dι_e,Framed.dι_e]
  rfl

variable {S : Slab.{u}} {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)
    {V : Fin 3 × Strategy.Pair → S.M → ℝ}

include P in
/-- A smooth array of the slab in the labels is smooth on the closed product. -/
theorem label_smooth {ι : Type*} {U : ι → S.M → ℝ} (hU : ∀ a, SmoothScalar A₄ (U a)) (a : ι) :
    ContDiffOn ℝ ∞ (fun z => U a (F z)) (slab S.τ) :=
  (LowReference.smooth_iff S.positive).mp (Optical.Lapse.Labels.scalar_smooth P (hU a))

/-- **The eleven norms.** For the product of a slab in normal labels, the sum of the leaf norms of
Proposition `st:preliminaries:reference-initial:bounds` is the sum `N_init` of the slab. -/
theorem output_eq (hV : ∀ k, SmoothScalar A₄ (V k))
    (h₁ : ∀ p ∈ (framed P S.setting).slabMetric.slab, (framed P S.setting).slabMetric.n p ≤ 1)
    (h₂ : (framed P S.setting).slabMetric.lorentzian.toSmoothMetric.Vacuum)
    (h₃ : ∀ p ∈ (framed P S.setting).slabMetric.slab,
      shapeTrace (framed P S.setting).slabMetric p = 0)
    (h : SlabFrame (framed P S.setting).slabMetric (spatialFrame (framed P S.setting))) :
    initialOutput (V := ⟨S.τ,S.positive,(framed P S.setting).slabMetric,h₁,h₂,h₃⟩) h
      (arrayField fun k z => V k (F z)) = initialSum S V := by
  let B := framed P S.setting
  have hm : B.Maximal := Optical.Lapse.Labels.maximal
  let C := Framed.setting hm
  let r : B.times := ⟨0,left_mem_Icc.mpr S.positive.le⟩
  let e₀ : Unit × Strategy.Pair ≃ Strategy.Pair := Equiv.punitProd _
  let T : Unit × Strategy.Pair → ChartPoint → ℝ := fun k => B.pairs₀ k.2
  let W : Fin 3 × Strategy.Pair → ChartPoint → ℝ := fun k z => V k (F z)
  have hW : LabelArray S F V W := fun _ _ _ => rfl
  have sW : ∀ k, ContDiffOn ℝ ∞ (W k) (slab S.τ) := label_smooth P hV
  have sW' : ∀ k, ContDiffOn ℝ ∞ (B.dt W k) (slab S.τ) := fun k => B.dT_smooth (sW k)
  have sT : ∀ k, ContDiffOn ℝ ∞ (T k) (slab S.τ) := fun k => B.pairs₀_smooth k.2
  have hd {ι : Type} {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S.τ)) :
      C.derivArray (arrayField U ∘ incl) = arrayField (B.d U) ∘ incl :=
    funext (setting_derivArray hU)
  have ht {ι : Type} {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (slab S.τ)) :
      C.timeArray (arrayField U ∘ incl) = arrayField (B.dt U) ∘ incl :=
    funext (setting_timeArray hU)
  have e₁ : curvEntries C = arrayField B.R ∘ incl := funext setting_curvEntries
  have e₂ : C.spatialEntries = arrayField B.pairs ∘ incl := funext setting_spatialEntries
  have e₃ : C.temporalEntries = arrayField T ∘ incl := funext setting_temporalEntries
  have key : ∀ D : Connection.Setting A B.field (cutClock B.times), D = C →
      leafNorm (leafGram B.slabMetric 0) 2 (fun x : X => curvEntries D (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2 (fun x : X => D.spatialEntries (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2 (fun x : X => D.derivArray D.spatialEntries (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2 (fun x : X => D.timeArray D.spatialEntries (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 4 (fun x : X => D.temporalEntries (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2 (fun x : X => D.derivArray D.temporalEntries (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 3 (fun x : X => D.derivArray D.temporalEntries (r,x)) +
      leafNorm (leafGram B.slabMetric 0) (3/2)
        (fun x : X => D.derivArray (D.derivArray D.temporalEntries) (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2 (fun x : X => D.derivArray (arrayField W ∘ incl) (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2
        (fun x : X => D.derivArray (D.derivArray (arrayField W ∘ incl)) (r,x)) +
      leafNorm (leafGram B.slabMetric 0) 2
        (fun x : X => D.derivArray (D.timeArray (arrayField W ∘ incl)) (r,x)) =
      initialSum S V := by
    rintro _ rfl
    have a₁ : LabelArray S F S.A B.pairs := spatial_array
    have a₂ : LabelArray S F S.A₀ B.pairs₀ := temporal_array
    have a₃ : LabelArray S F (S.grad S.A₀) (B.d B.pairs₀) := a₂.grad S.A₀_smooth
    have a₄ : LabelArray S F (S.grad (S.grad S.A₀)) (B.d (B.d B.pairs₀)) :=
      a₃.grad (Slab.grad_smooth S.A₀_smooth)
    rw [e₁,e₂,e₃,hd B.pairs_smooth,ht B.pairs_smooth,hd sT,hd (B.d_smooth sT),hd sW,ht sW,
      hd (B.d_smooth sW),hd sW']
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact (curvature_array (P := P)).slice (P := P) (Equiv.refl _) 2
    · exact a₁.slice (P := P) (Equiv.refl _) 2
    · exact (a₁.grad (P := P) S.A_smooth).slice (P := P) (Equiv.refl _) 2
    · exact (a₁.time (P := P) S.A_smooth).slice (P := P) (Equiv.refl _) 2
    · exact a₂.slice (P := P) e₀ 4
    · exact a₃.slice (P := P) ((Equiv.refl _).prodCongr e₀) 2
    · exact a₃.slice (P := P) ((Equiv.refl _).prodCongr e₀) 3
    · exact a₄.slice (P := P) ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr e₀)) (3/2)
    · exact (hW.grad (P := P) hV).slice (P := P) (Equiv.refl _) 2
    · exact ((hW.grad (P := P) hV).grad (P := P) (Slab.grad_smooth hV)).slice (P := P)
        (Equiv.refl _) 2
    · exact ((hW.time (P := P) hV).grad (P := P) (Slab.time_smooth hV)).slice (P := P)
        (Equiv.refl _) 2
  exact key _ (setting_framed B h hm h₃)

end Sum

end Curvature.Terminal.ReferenceBuffer

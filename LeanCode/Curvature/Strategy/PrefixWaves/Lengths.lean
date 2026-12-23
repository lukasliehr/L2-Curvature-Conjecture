import Curvature.Recovery.Setting.Arrays
import Curvature.Strategy.Framed.Estimates.Rules
import Curvature.Strategy.PrefixWaves.Slices
import Curvature.Strichartz.FixedFace.Lengths

/-!
# The arrays of a prefix on its labelled product

For `st:fd152-2:wave-norms`. The connection entries, their frame derivatives and the lapse of the
labelled product are those of the framed product at the same point, on every window. Thus the
lengths of the independent entries in the fixed-face data are the lengths of the arrays in the
bounds (B3) and (B4), and the slice norms and the norms in time use the same measures.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Atoms (connection)
open Connection (upperSquares matrix)
open Optical.Lapse (slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window spatialLen spatialGradLen temporalLen temporalGradLen temporalTimeLen
  lapseLen gradLen)
open Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} (G : Geometry S d) (W : Window S) (q : W.J × Space)

theorem incl_slab : incl q ∈ slab S := ⟨W.sub q.1.property,mem_univ _⟩

/-- The lowered connection entries of the labelled product. -/
theorem labelled_conn (μ α γ : Fin 4) :
    connection (G.labelled.setting W) μ q α γ = G.conn μ α γ (incl q) := by
  have h := (G.labelled.etale W).A_map G.labelled.frame (G.labelled.setting W)
    (G.labelled.setting_frame W) q μ
  exact (congrArg (fun B => Connection.lower B α γ) h).trans
    (Optical.Lapse.Framed.setting_conn (hm := G.maximal) μ α γ (G.labelled.into W q))

/-- The frame derivatives of a function on the slab. -/
theorem labelled_deriv {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S)) (μ : Fin 4) :
    Connection.D A ((G.labelled.setting W).e μ) (f ∘ incl) q =
      fderivWithin ℝ f (slab S) (incl q) (G.e μ (incl q)) := by
  have hm : MDifferentiable A 𝓘(ℝ,ℝ) (f ∘ incl : G.labelled.J × Space → ℝ) :=
    (hf.contMDiffOn.comp_contMDiff incl_smooth
      fun p => ⟨p.1.property,mem_univ _⟩).mdifferentiable (by simp)
  exact ((G.labelled.etale W).D_map G.labelled.frame (G.labelled.setting W)
    (G.labelled.setting_frame W) q hm μ).trans
      (Optical.Lapse.Framed.setting_D (hm := G.maximal) hf μ (G.labelled.into W q))

theorem labelled_conn_deriv (μ ν α γ : Fin 4) :
    matrix (Connection.D A ((G.labelled.setting W).e μ)) (connection (G.labelled.setting W) ν) q
      α γ = fderivWithin ℝ (G.conn ν α γ) (slab S) (incl q) (G.e μ (incl q)) := by
  refine Eq.trans ?_ (labelled_deriv G W q (G.conn_smooth ν α γ) μ)
  exact congrArg (fun f => Connection.D A ((G.labelled.setting W).e μ) f q)
    (funext fun p => labelled_conn G W p ν α γ)

/-- The lapse of the labelled product. -/
theorem labelled_lapse : G.labelled.n W q = G.n (incl q) :=
  (G.labelled.n_into W q).trans (G.slabMetric.lapse_eq (G.labelled.into W q))

theorem spatialLen_eq : spatialLen (G.labelled.setting W) q = len G.pairs (incl q) := by
  refine congrArg Real.sqrt ?_
  simp only [Atoms.spatialConnectionSq,Recovery.upperSquares_pairs,labelled_conn]
  exact (Fintype.sum_prod_type (fun a : Fin 3 × Pair => G.pairs a (incl q) ^ 2)).symm

theorem spatialGradLen_eq :
    spatialGradLen (G.labelled.setting W) q = len (G.d G.pairs) (incl q) := by
  refine congrArg Real.sqrt ?_
  simp only [Atoms.spatialMatrixDerivativeSq,Recovery.upperSquares_pairs,labelled_conn_deriv]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type
    (fun a : Fin 3 × Fin 3 × Pair => G.d G.pairs a (incl q) ^ 2)).symm
  exact Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_prod_type (fun a : Fin 3 × Pair => G.d G.pairs (i,a) (incl q) ^ 2)).symm

theorem temporalLen_eq : temporalLen (G.labelled.setting W) q = len G.pairs₀ (incl q) := by
  refine congrArg Real.sqrt ?_
  simp only [Recovery.upperSquares_pairs,labelled_conn]
  rfl

theorem temporalGradLen_eq :
    temporalGradLen (G.labelled.setting W) q = len (G.d G.pairs₀) (incl q) := by
  refine congrArg Real.sqrt ?_
  simp only [Atoms.spatialMatrixDerivativeSq,Recovery.upperSquares_pairs,labelled_conn_deriv]
  exact (Fintype.sum_prod_type (fun a : Fin 3 × Pair => G.d G.pairs₀ a (incl q) ^ 2)).symm

theorem temporalTimeLen_eq :
    temporalTimeLen (G.labelled.setting W) q = len (G.dt G.pairs₀) (incl q) := by
  refine congrArg Real.sqrt ?_
  simp only [Recovery.upperSquares_pairs,labelled_conn_deriv]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun v => fderivWithin ℝ
    (G.conn 0 a.val.1 a.val.2) (slab S) (incl q) v ^ 2) (G.adapted _ (incl_slab W q))

theorem lapseLen_eq :
    lapseLen (G.labelled.setting W) q = len (G.ds (Real.log ∘ G.n)) (incl q) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  have h := (G.labelled.etale W).A_map G.labelled.frame (G.labelled.setting W)
    (G.labelled.setting_frame W) q 0
  have h₁ := congrArg (fun B => B i.succ 0) (h.trans
    (Optical.Lapse.Framed.setting_A (hm := G.maximal) 0 (G.labelled.into W q)))
  exact ((G.labelled.setting W).boost_entries q i i).2.2.2.1.symm.trans
    (h₁.trans (G.log_lapse (incl_slab W q) i).symm)

/-- The derivative of the lapse along the unit normal. -/
theorem labelled_rate : (G.labelled.setting W).T (G.labelled.n W) = G.dT G.n ∘ incl := by
  funext p
  have hn : G.labelled.n W = G.n ∘ incl := funext fun p => labelled_lapse G W p
  rw [hn]
  exact (labelled_deriv G W p G.lapse_smooth 0).trans
    (congrArg (fderivWithin ℝ G.n (slab S) (incl p)) (G.adapted _ (incl_slab W p)))

theorem rateLen_eq :
    gradLen (G.labelled.setting W) ((G.labelled.setting W).T (G.labelled.n W)) q =
      len (G.ds (G.dT G.n)) (incl q) := by
  rw [labelled_rate]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
    (labelled_deriv G W q (G.dT_smooth G.lapse_smooth) i.succ))

/-- The slice volumes of the labelled product are the leaf measures. -/
theorem labelled_measure (r : W.J) : G.labelled.μ (G.labelled.time W r) = G.leaf r.val := by
  have hm : G.labelled.g (G.labelled.time W r) = G.leafMetric r.val := by
    funext x
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      G.toFramed.slice_metric (G.labelled.time W r) x v w
  have h : ∀ {g g' : BilinearField 𝓘(ℝ,Space) Space} (hg : IsRiemannian 𝓘(ℝ,Space) g)
      (hg' : IsRiemannian 𝓘(ℝ,Space) g'), g = g' →
        hg.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) =
          hg'.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ) := by
    rintro g g' hg hg' rfl
    rfl
  exact (h (G.labelled.riemannian (G.labelled.time W r))
    (G.leaf_riemannian (W.sub r.property)) hm).trans
    (G.leaf_volume (W.sub r.property)).symm

/-- The slice norm of a length is the leaf norm of the array. -/
theorem labelled_norm {ι : Type*} [Fintype ι] {f : W.J × Space → ℝ} {U : ι → Event → ℝ}
    (h : ∀ q, f q = len U (incl q)) (p : ℝ≥0∞) (r : W.J) :
    G.labelled.norm W p f r = G.leafNorm r.val p U := by
  unfold ProductSlab.Framed.norm Optical.Lapse.Framed.leafNorm
  rw [labelled_measure]
  exact congrArg (fun F => eLpNorm F p (G.leaf r.val)) (funext fun x => h (r,x))

/-- The norms in time over the full window use Lebesgue measure on `[0,S]`. -/
theorem full_time (F : ℝ → ℝ≥0∞) (q : ℝ≥0∞) : eLpNorm F q (volume.restrict (Icc 0 S)) =
    ProductSlab.Framed.timeNorm G.labelled.full q (F ∘ Subtype.val) := by
  have h := (MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0:ℝ)) (b := S)))
  have hm : (volume.comap (Subtype.val : Icc 0 S → ℝ)).map Subtype.val =
      volume.restrict (Icc 0 S) := map_comap_subtype_coe measurableSet_Icc volume
  rw [← hm]
  exact h.eLpNorm_map_measure

/-- The mixed norms over the full window use Lebesgue measure on `[0,S]`. -/
theorem labelled_mixed {ι : Type*} [Fintype ι] {f : G.labelled.full.J × Space → ℝ}
    {U : ι → Event → ℝ} (h : ∀ q, f q = len U (incl q)) (q p : ℝ≥0∞) :
    G.labelled.mixed G.labelled.full q p f = G.mixed q p U := by
  have he : G.labelled.norm G.labelled.full p f =
      (fun t => G.leafNorm t p U) ∘ Subtype.val :=
    funext fun r => labelled_norm G G.labelled.full h p r
  unfold ProductSlab.Framed.mixed
  rw [he]
  exact (full_time G (fun t => G.leafNorm t p U) q).symm

end Curvature.Strategy.PrefixWaves

import Curvature.LeafHessian.Data
import Curvature.LowReference.JetData
import Curvature.Strategy.Framed.Estimates.LeafFrame

/-!
# Data for the normalized potential on a fixed window

Definition `st:fm154-4:potential-data`. A normal datum of size `m` whose leaves carry the chart data
of the scalar Hessian in the given labels and the given spatial frame, with bounds of `dn` and `TA`.
The additional fields give the data of `st:fm180-5:jet-data` on the same product. The potential `B`
has lowered entries. `Connection.lower` is the multiplication by `diag(-1,1,1,1)` from the left,
which is its own inverse, so `lower B` is the potential with mixed entries of those data.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (lower sign sign_mul)
open Framed (len)
open Harmonic (X)
open LeafHessian (HessianData Tolerances)
open LowReference (HomogeneousField IsPotential JetData LeafPoisson)
open MetricWeights (Comparable)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (CollarCover)

/-- The parameters of `st:fm154-4:potential-data`: numbers `Λ, L, R_*, K_ℓ ≥ 1`, an admissible
family `N` of Euclidean constants and the tolerances `γ, β` for it. -/
structure PotentialParameters where
  Λ : ℝ
  L : ℝ
  R : ℝ
  K : ℝ
  N : ℝ → ℝ
  γ : ℝ
  β : ℝ
  one_le_Λ : 1 ≤ Λ
  one_le_L : 1 ≤ L
  one_le_R : 1 ≤ R
  one_le_K : 1 ≤ K
  tolerances : Tolerances N γ β

/-- **Definition** `st:fm154-4:potential-data`. The potential `B` has lowered skew entries, smooth
up to both caps. No norm of `B` enters the size. -/
structure PotentialData (P : PotentialParameters) (S m : ℝ) extends NormalData S m where
  charts : ∀ {t : ℝ} (ht : t ∈ Icc 0 S), HessianData cartesian (toNormalData.leafBasis ht)
    (toNormalData.leaf_riemannian ht) P.R P.K P.γ P.β
  comparison : ∀ z ∈ slab S, ∀ v, P.Λ⁻¹ * ‖v‖^2 ≤ g z v v ∧ g z v v ≤ P.Λ * ‖v‖^2
  lapse : ∀ z ∈ slab S, n z ∈ Icc (1/2:ℝ) 1
  gradient : toNormalData.mixed ⊤ 2 (toNormalData.ds n) +
    (⨆ z ∈ slab S, ENNReal.ofReal (len (toNormalData.ds n) z)) ≤ ENNReal.ofReal (P.L*m)
  rate : toNormalData.mixed ⊤ 2 (toNormalData.dt toNormalData.pairs) ≤ ENNReal.ofReal m
  energy : ∀ t ∈ Icc 0 S, HomogeneousField fun x : X => 1 - n (t,x)
  cover : CollarCover toNormalData.toFramed
  B : Fin 3 → ChartPoint → Connection.Mat
  smooth_B : ∀ i α β, ContDiffOn ℝ ∞ (fun z => B i z α β) (slab S)
  skew : ∀ i, ∀ z ∈ slab S, ∀ α β, B i z α β = -B i z β α
  potential : IsPotential toNormalData.toFramed fun i z => lower (B i z)

/-- The matrices `(curl A)_i = ∑ ε_{ijl} e_j A_l` in lowered entries, with `ε₁₂₃ = 1`. -/
def Framed.loweredCurl {s : ℝ} (G : Framed s) (i : Fin 3) (z : ChartPoint) : Connection.Mat :=
  Matrix.of fun α β => ∑ j, ∑ l, WeylArray.epsilon i j l * G.ds (G.conn l.succ α β) j z

/-- Lowering the first internal index twice is the identity. -/
theorem lower_lower (U : Connection.Mat) : lower (lower U) = U := by
  ext α β
  change sign α * (sign α * U α β) = U α β
  rw [← mul_assoc,sign_mul,one_mul]

/-- The sign of a row commutes with the frame derivatives. -/
theorem Framed.lower_curl {s : ℝ} (G : Framed s) {z : ChartPoint} (hz : z ∈ slab s) (i : Fin 3) :
    lower (LowReference.curl G i z) = G.loweredCurl i z := by
  ext α β
  change sign α * ∑ j, ∑ l, WeylArray.epsilon i j l * G.d G.spatial (j,l,α,β) z =
    ∑ j, ∑ l, WeylArray.epsilon i j l * G.ds (G.conn l.succ α β) j z
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have h : G.ds (G.conn l.succ α β) j z = sign α * G.d G.spatial (j,l,α,β) z :=
    G.ds_const_mul (G.A_smooth l.succ α β) hz (sign α) j
  rw [h]
  ring

/-- The weak equation on a leaf is homogeneous in the source and the solution. -/
theorem leafPoisson_const_mul {s t : ℝ} {G : Framed s} {f u : X → ℝ} (h : LeafPoisson G t f u)
    (c : ℝ) : LeafPoisson G t (fun x => c * f x) fun x => c * u x := by
  obtain ⟨h₆,V,hV,hV₂,he⟩ := h
  refine ⟨h₆.const_mul c,fun x => c • V x,⟨((hV.2 0).smul c).source,fun j => (hV.2 j).smul c⟩,
    hV₂.const_smul c,fun φ hφ hc => ?_⟩
  have h₁ (x : X) : LowReference.inversePairing G t x (c • V x) (classicalGradient φ x) =
      c * LowReference.inversePairing G t x (V x) (classicalGradient φ x) := by
    simp only [LowReference.inversePairing,Finset.mul_sum,PiLp.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [h₁,mul_assoc,integral_const_mul,he φ hφ hc]

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m) {t : ℝ}

/-- The geometric data of `st:fm180-5:jet-data` on this very product, with the same labels, normal,
frame and comparison constant. -/
def jet : JetData S P.Λ where
  toFramed := D.toFramed
  time := D.time
  one := P.one_le_Λ
  lapse := D.lapse
  comparison := D.comparison
  vacuum := D.vacuum
  maximal := D.maximal
  coulomb := D.coulomb
  energy := D.energy
  cover := D.cover

/-- The potential with mixed entries is a potential of the geometric data. -/
theorem jet_potential : IsPotential D.jet.toFramed fun i z => lower (D.B i z) := D.potential

/-- The leaves are complete. -/
theorem complete (ht : t ∈ Icc 0 S) : (D.leaf_riemannian ht).LengthComplete :=
  D.jet.leaf_complete ht

/-- Each lowered entry of `B` lies in `L⁶(dx)`, has its weak gradient in `L²(dx)` and solves
`-Δ_g B = curl A` in the sense of real compact tests. -/
theorem poisson (ht : t ∈ Icc 0 S) (i : Fin 3) (α β : Fin 4) :
    LeafPoisson D.toFramed t (fun x => D.loweredCurl i (t,x) α β) fun x => D.B i (t,x) α β := by
  have hB : (fun x : X => D.B i (t,x) α β) = fun x => sign α * lower (D.B i (t,x)) α β :=
    funext fun x => (congrFun (congrFun (lower_lower (D.B i (t,x))) α) β).symm
  have hC : (fun x : X => D.loweredCurl i (t,x) α β) =
      fun x => sign α * LowReference.curl D.toFramed i (t,x) α β :=
    funext fun x => (congrFun (congrFun (D.lower_curl ⟨ht,mem_univ x⟩ i) α) β).symm
  rw [hB,hC]
  exact leafPoisson_const_mul (D.potential t ht i α β) (sign α)

/-- The bounds (D1) in the original coordinates. -/
theorem flux (ht : t ∈ Icc 0 S) : Comparable (D.leafMetric t) 2 ∧
    eLpNorm (LeafInverse.fluxError cartesian (D.leafMetric t)) ⊤ volume ≤ ENNReal.ofReal P.γ ∧
      P.γ ≤ Elliptic.Flat.margin := by
  refine ⟨?_,LeafHessian.flux_margin P.tolerances (D.charts ht)⟩
  have h := (D.charts ht).comparable
  rwa [cartesian_metric] at h

end PotentialData

end Curvature.Optical.Lapse

import Curvature.Recovery.Entry.Laplacian
import Curvature.Recovery.Entry.Weighted
import Curvature.Recovery.ForcingClasses.CurlDual

/-!
# The massless forcing on the fixed-phase prefix

Theorem `st:a20-massless:forcing`. Let `P` be a smooth triple of lowered skew matrices with
`-ΔP = curl A` on a product with low forcing data. For an independent entry `u` the arrays (B6) and
(B7) contain the two contractions of `u`, and `f = -Δu` is a lowered entry of the curl. So
`□f + R_u` is bounded in `L²_t Ḣ⁻¹`, and the equation `-Δ(n²F) = n²(□f + R_u)` controls `F = □u`.
A general entry is a multiple by `1`, `-1` or `0` of an independent one.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Mat)
open DivCurl (arrayNorm)
open Framed (len)
open GlobalChart (sobolevFactor)
open Recovery.ForcingClasses (transportArray nullArray crossArray signed_curl_dual)
open ReferenceLapse (one_le_sobolev)
open Strategy (Pair)

variable {Λ L S m s U b c : ℝ} {u v : ChartPoint → ℝ} {z : ChartPoint}

namespace Framed

/-! ### The arrays of the potential -/

section Arrays

variable (B : Framed s) (P : Fin 3 → ChartPoint → Mat)

/-- The array (B6) with the entries `∑_j (A_j)_{αβ} e_j e_μ (P_l)_{γδ}`. -/
def potentialArray (a : Pair × (Fin 4 × (Fin 3 × Pair))) (z : ChartPoint) : ℝ :=
  ∑ j : Fin 3, B.pairs (j,a.1) z *
    B.ds (B.along a.2.1 fun y => P a.2.2.1 y a.2.2.2.val.1 a.2.2.2.val.2) j z

/-- The array (B7) with the entries `∑_j 𝐑(e_α,e_β,e_j,e₀) e_j (P_l)_{γδ}`. Here `B.R` is the
all-covariant curvature `𝓡`, which has the same entries as `𝐑` by pair symmetry. -/
def electricArray (a : (Fin 4 × Fin 4) × (Fin 3 × Pair)) (z : ChartPoint) : ℝ :=
  ∑ j : Fin 3, B.R (a.1.1,a.1.2,j.succ,0) z *
    B.ds (fun y => P a.2.1 y a.2.2.val.1 a.2.2.val.2) j z

/-- A subarray has at most the norm of the whole array. -/
theorem bulk_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {φ : κ → ι}
    (hφ : Function.Injective φ) (V : ι → ChartPoint → ℝ) :
    B.bulk (fun k => V (φ k)) ≤ B.bulk V :=
  eLpNorm_mono_real fun z => (Real.norm_of_nonneg (len_nonneg _ _)).trans_le
    (arrayNorm_injective hφ fun a => V a z)

/-- The contraction `X` of an entry is a subarray of (B6). -/
theorem contractionX_bulk (l : Fin 3) (κ : Pair) :
    B.bulk (B.contractionX fun y => P l y κ.val.1 κ.val.2) ≤ B.bulk (B.potentialArray P) :=
  B.bulk_reindex (φ := fun a : Fin 4 × Pair => (a.2,(a.1,(l,κ)))) (fun a a' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.1) (B.potentialArray P)

/-- The contraction `Y` of an entry is the subarray of (B7) with the first pair `(i,0)`. -/
theorem contractionY_bulk (l : Fin 3) (κ : Pair) :
    B.bulk (B.contractionY fun y => P l y κ.val.1 κ.val.2) ≤ B.bulk (B.electricArray P) :=
  B.bulk_reindex (φ := fun i : Fin 3 => ((i.succ,0),(l,κ))) (fun i i' h => by
    simp only [Prod.mk.injEq,Fin.succ_inj] at h
    exact h.1.1) (B.electricArray P)

end Arrays

/-! ### Multiples of an entry -/

theorem laplacianRest_smooth (B : Framed s) (hu : ContDiffOn ℝ ∞ u (slab s)) :
    ContDiffOn ℝ ∞ (B.laplacianRest u) (slab s) :=
  have hF := B.box_smooth hu
  (((B.box_smooth (B.lap_smooth hu)).sub (B.lap_smooth hF)).sub
    (contDiffOn_const.mul (.sum fun i _ => (B.a_smooth i).mul (B.ds_smooth hF i)))).sub
      ((contDiffOn_const.mul ((ContDiffOn.sum fun i _ => .sum fun j _ =>
        (B.kk_smooth i j).pow 2).add (.sum fun i _ => (B.a_smooth i).pow 2))).mul hF)

section Scale

variable (B : Framed s) (hu : ContDiffOn ℝ ∞ u (slab s)) (h : ∀ y ∈ slab s, v y = c * u y)
  (hz : z ∈ slab s)
include hu h hz

theorem ds_scale (i : Fin 3) : B.ds v i z = c * B.ds u i z :=
  (B.ds_congr hz h i).trans (B.ds_const_mul hu hz c i)

theorem dT_scale : B.dT v z = c * B.dT u z :=
  (B.dT_congr hz h).trans (DFunLike.congr_fun ((((hu.differentiableOn (by simp) z
    hz).hasFDerivWithinAt).const_mul c).fderivWithin (B.unique z hz)) _)

theorem lap_scale : B.lap v z = c * B.lap u z := by
  rw [lap,lap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [B.ds_scale (B.ds_smooth hu l) (fun y hy => B.ds_scale hu h hy l) hz l,B.ds_scale hu h hz l]
  ring

theorem box_scale : B.box v z = c * B.box u z := by
  rw [box,box,spatialWave,spatialWave,B.lap_scale hu h hz,
    B.dT_scale (B.dT_smooth hu) (fun y hy => B.dT_scale hu h hy) hz]
  simp only [B.ds_scale hu h hz]
  rw [mul_add,mul_add,Finset.mul_sum]
  have hs : ∑ i, B.a i z * (c * B.ds u i z) = ∑ i, c * (B.a i z * B.ds u i z) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

/-- The forcing `□f + R_u` with `f = -Δu` is homogeneous in `u`. -/
theorem forcing_scale : B.box (fun y => -B.lap v y) z + B.laplacianRest v z =
    c * (B.box (fun y => -B.lap u y) z + B.laplacianRest u z) := by
  have hl : ∀ y ∈ slab s, B.lap v y = c * B.lap u y := fun y hy => B.lap_scale hu h hy
  have hb : ∀ y ∈ slab s, B.box v y = c * B.box u y := fun y hy => B.box_scale hu h hy
  have hl' : ∀ y ∈ slab s, -B.lap v y = c * -B.lap u y := fun y hy => by rw [hl y hy]; ring
  rw [B.box_scale (B.lap_smooth hu).neg hl' hz,laplacianRest,laplacianRest,
    B.box_scale (B.lap_smooth hu) hl hz,B.lap_scale (B.box_smooth hu) hb hz,hb z hz]
  simp only [B.ds_scale (B.box_smooth hu) hb hz]
  have hs : ∑ i, B.a i z * (c * B.ds (B.box u) i z) = c * ∑ i, B.a i z * B.ds (B.box u) i z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

end Scale

end Framed

/-! ### The hypotheses -/

/-- The hypotheses of `st:a20-massless:forcing` on a triple `P` of lowered skew matrices: `-ΔP` is
the curl of the connection, the slices of `F = □u` lie in `E` for almost every time and the low
norms are at most `Um` for every independent entry `u`, and the quantities (B5), (B6), (B7) in
`L²(dV)` and (B9), (B10) in the gradient dual are at most `b`. -/
structure MasslessTriple (D : LowForcingData Λ L S m) (U b : ℝ) (P : Fin 3 → ChartPoint → Mat) :
    Prop where
  size_le : m^2 ≤ b
  smooth : ∀ l α β, ContDiffOn ℝ ∞ (fun z => P l z α β) (slab S)
  skew : ∀ l, ∀ z ∈ slab S, ∀ α β, P l z α β = -P l z β α
  poisson : ∀ l, ∀ z ∈ slab S, ∀ α β, -D.lap (fun y => P l y α β) z = D.loweredCurl l z α β
  energy : ∀ (l : Fin 3) (κ : Pair), ∀ᵐ t ∂volume.restrict (Icc 0 S),
    EnergySlice t (D.box fun y => P l y κ.val.1 κ.val.2)
  low : ∀ (l : Fin 3) (κ : Pair), let u : ChartPoint → ℝ := fun y => P l y κ.val.1 κ.val.2
    D.mixed ⊤ 2 (D.ds u) + (D.mixed ⊤ 6 (D.ds u) + D.mixed ⊤ 6 (fun _ : Unit => D.dT u)) +
      (D.mixed ⊤ 2 (fun _ : Unit => D.spatialWave u) + D.mixed ⊤ 2 (D.hessArray u) +
        D.mixed ⊤ 2 (D.ds (D.dT u)) + D.mixed ⊤ 2 (D.dt (D.ds u))) ≤ ENNReal.ofReal (U*m)
  transport : D.bulk (transportArray D.toFramed) ≤ ENNReal.ofReal b
  potential : D.bulk (D.potentialArray P) ≤ ENNReal.ofReal b
  electric : D.bulk (D.electricArray P) ≤ ENNReal.ofReal b
  null : D.mixedArrayDual (nullArray D.toFramed) ≤ ENNReal.ofReal b
  cross : D.mixedArrayDual (crossArray D.toFramed) ≤ ENNReal.ofReal b

namespace MasslessTriple

variable {D : LowForcingData Λ L S m} {P : Fin 3 → ChartPoint → Mat} (H : MasslessTriple D U b P)
include H

/-- Every independent entry is a scalar datum. -/
theorem entry (hU : 1 ≤ U) (l : Fin 3) (κ : Pair) :
    ScalarEntry D U b fun y => P l y κ.val.1 κ.val.2 where
  one_le_U := hU
  size_le := H.size_le
  smooth := H.smooth l _ _
  low := H.low l κ
  potential := (D.contractionX_bulk P l κ).trans H.potential
  electric := (D.bulk_fieldY _).trans_le ((D.contractionY_bulk P l κ).trans H.electric)

/-- Every entry is a multiple by `1`, `-1` or `0` of an independent one. -/
theorem entry_multiple (l : Fin 3) (α β : Fin 4) : ∃ (c : ℝ) (κ : Pair), |c| ≤ 1 ∧
    ∀ z ∈ slab S, P l z α β = c * P l z κ.val.1 κ.val.2 := by
  rcases lt_trichotomy α β with h | h | h
  · exact ⟨1,⟨(α,β),h⟩,abs_one.le,fun z _ => (one_mul _).symm⟩
  · subst h
    refine ⟨0,⟨(0,1),by decide⟩,abs_zero.trans_le zero_le_one,fun z hz => ?_⟩
    linarith [H.skew l z hz α α]
  · exact ⟨-1,⟨(β,α),h⟩,by rw [abs_neg,abs_one],fun z hz => by
      rw [H.skew l z hz α β,neg_one_mul]⟩

end MasslessTriple

/-- The estimates for one scalar, with the bound of `□f + R_u` as input. -/
theorem ScalarEntry.wave_bounds {D : LowForcingData Λ L S m} (H : ScalarEntry D U b u)
    (hE : ∀ᵐ t ∂volume.restrict (Icc 0 S), EnergySlice t (D.box u)) {e : ℝ}
    (hR : DualBound D.toFields (fun z => D.box (fun y => -D.lap u y) z + D.laplacianRest u z) e) :
    D.mixed 2 2 (D.ds (D.box u)) ≤ ENNReal.ofReal (4 * (1 + 4*L*sobolevFactor Λ)^2 * e) ∧
      D.mixed 2 6 (fun _ : Unit => D.box u) ≤
        ENNReal.ofReal (sobolevFactor Λ * (4 * (1 + 4*L*sobolevFactor Λ)^2 * e)) := by
  have hσ : 0 ≤ sobolevFactor Λ := zero_le_one.trans (one_le_sobolev D.one_le_Λ)
  have hs := H.smooth
  have hl : ContDiffOn ℝ ∞ (fun y => -D.lap u y) (slab S) := (D.lap_smooth hs).neg
  obtain ⟨-,h₁,h₂⟩ := lapse_weighted_energy D (D.box_smooth hs)
    ((D.box_smooth hl).add (D.laplacianRest_smooth hs))
      (fun z hz => D.lapse_square_equation D.maximal D.vacuum hs hz) hE
  have h : D.mixed 2 2 (D.ds (D.box u)) ≤
      ENNReal.ofReal (4 * (1 + 4*L*sobolevFactor Λ)^2 * e) :=
    (h₁.trans (mul_le_mul_right hR.le _)).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
  exact ⟨h,(h₂.trans (mul_le_mul_right h _)).trans_eq (ENNReal.ofReal_mul hσ).symm⟩

/-- **Theorem** `st:a20-massless:forcing`. For `Λ, L, U ≥ 1` there are `K, C ≥ 1` with the following
property. On a product with low forcing data at `(Λ,L)` of size `m` let `P` be a triple with the
hypotheses `MasslessTriple` at `U` and `b ≥ m²`. For every entry `u`, with `f = -Δu` and `F = □u`,
the forcing `□f + R_u` is at most `K b` in `L²_t Ḣ⁻¹`, and `dF` in `L²(dV)` and `F` in `L²_t L⁶`
cost at most `C b`. The splitting `T²u = H - F` holds through both caps. -/
theorem massless_forcing (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hU : 1 ≤ U) : ∃ K C : ℝ, 1 ≤ K ∧ 1 ≤ C ∧
    ∀ {S m b : ℝ} (D : LowForcingData Λ L S m) {P : Fin 3 → ChartPoint → Mat},
      MasslessTriple D U b P → ∀ (l : Fin 3) (α β : Fin 4),
        let u : ChartPoint → ℝ := fun z => P l z α β
        D.mixedDual (fun z => D.box (fun y => -D.lap u y) z + D.laplacianRest u z) ≤
            ENNReal.ofReal (K*b) ∧
          D.bulk (D.ds (D.box u)) + D.mixed 2 6 (fun _ : Unit => D.box u) ≤
            ENNReal.ofReal (C*b) ∧
          ∀ z ∈ slab S, D.dT (D.dT u) z = D.spatialWave u z - D.box u z := by
  have hσ : 1 ≤ sobolevFactor Λ := one_le_sobolev hΛ
  obtain ⟨C₁,hC₁,h₁⟩ := signed_curl_dual hΛ hL
  obtain ⟨C₂,hC₂,h₂⟩ := laplacian_commutator hΛ hL hU
  set N : ℝ := 4 * (1 + 4*L*sobolevFactor Λ)^2 with hN
  have hN₁ : 1 ≤ N := by
    have h : 1 ≤ (1 + 4*L*sobolevFactor Λ)^2 :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    linarith
  refine ⟨C₁ + C₂,(1 + sobolevFactor Λ) * (N * (C₁ + C₂)),by linarith,?_,
    fun {S m b} D {P} H l α β => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le hN₁ (by linarith))
  obtain ⟨c,κ,hc,he⟩ := H.entry_multiple l α β
  set w : ChartPoint → ℝ := fun y => P l y κ.val.1 κ.val.2
  have hE := H.entry hU l κ
  have hw := hE.smooth
  have hb : 0 ≤ b := hE.size_nonneg
  have hf : DualBound D.toFields (D.box fun y => -D.lap w y) (C₁*b) := by
    have h : DualBound D.toFields (D.box fun z => D.loweredCurl l z κ.val.1 κ.val.2) (C₁*b) :=
      ⟨(D.box_smooth (Recovery.ForcingClasses.loweredCurl_smooth D.toFramed l _ _)).continuousOn,
        by positivity,h₁ D H.size_le H.transport H.null H.cross l _ _⟩
    refine h.congr fun y hy => ?_
    refine (D.box_scale (c := 1) (Recovery.ForcingClasses.loweredCurl_smooth D.toFramed l _ _)
      (fun x hx => ?_) hy).trans (one_mul _)
    rw [one_mul]
    exact H.poisson l x hx _ _
  have hr : DualBound D.toFields (D.laplacianRest w) (C₂*b) :=
    ⟨(D.laplacianRest_smooth hw).continuousOn,by positivity,(h₂ D hE).2⟩
  have hB := D.metricFamily
  have hR := hf.add hB hr
  rw [← add_mul] at hR
  obtain ⟨h₃,h₄⟩ := hE.wave_bounds (H.energy l κ) hR
  rw [← hN] at h₃ h₄
  intro u
  have hu : ContDiffOn ℝ ∞ u (slab S) := H.smooth l α β
  have hbox (y : ChartPoint) (hy : y ∈ slab S) : D.box u y = c * D.box w y := D.box_scale hw he hy
  refine ⟨?_,?_,fun z _ => by rw [Framed.box]; ring⟩
  · exact (((hR.scale hB c).weaken (mul_le_of_le_one_left hR.nonneg hc)).congr
      fun y hy => D.forcing_scale hw he hy).le
  · have h₅ : D.mixed 2 2 (D.ds (D.box u)) ≤ D.mixed 2 2 (D.ds (D.box w)) :=
      Fields.mixed_mono fun y hy => by
        refine ((congrArg arrayNorm (funext fun i => D.ds_scale (D.box_smooth hw) hbox hy i)).trans
          (arrayNorm_smul c fun i => D.ds (D.box w) i y)).trans_le ?_
        exact mul_le_of_le_one_left (Framed.len_nonneg _ _) hc
    have h₆ : D.mixed 2 6 (fun _ : Unit => D.box u) ≤ D.mixed 2 6 (fun _ : Unit => D.box w) :=
      Fields.mixed_mono fun y hy => by
        rw [Fields.len_unit,Fields.len_unit,hbox y hy,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hc
    have h₇ := (D.compared.bulk_bounds (U := D.ds (D.box u))
      (.of_continuous fun i => (D.ds_smooth (D.box_smooth hu) i).continuousOn)).1
    refine (add_le_add (h₇.trans (h₅.trans h₃)) (h₆.trans h₄)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end Curvature.Optical.Lapse

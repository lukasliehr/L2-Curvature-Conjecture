import Curvature.Initial.FarPacket.Pair
import Curvature.Initial.ScalarRows.Kernel

/-!
# The occupied directions as two tested caps

The fine supports are taken in full, with no restriction to the
nonzero part of either cutoff. The radial intervals are precisely
the whole input band.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ScalarAssembly (Width)

variable {N : Partitions} {Λ B : ℝ} {L : ℕ}

theorem occupied (h : Width) (i : N.Label h) (f : Bounds.D) (hi : N.piece h i f ≠ 0) :
    (tsupport (N.weight h i)).Nonempty := by
  by_contra hn
  apply hi
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [N.piece_ae h i f,Lp.coeFn_zero ℂ 2 volume] with ξ he hz
  change _ = (0:FIO.Scalar) ξ
  rw [he,hz]
  have hh : N.weight h i (Differentiate.unit ξ) = 0 := by
    by_contra hh
    exact hn ⟨Differentiate.unit ξ,subset_tsupport _ hh⟩
  simp [ScalarAssembly.angular,hh]

def level (N : Partitions) := ⌈max 1 (8 * N.C / N.margin)⌉₊

theorem level_one (N : Partitions) : 1 ≤ level N := by
  have hh := (le_max_left (1:ℝ) (8*N.C/N.margin)).trans (Nat.le_ceil _)
  exact_mod_cast hh

theorem threshold {P : Parameters} :
    min P.ε₀ (N.margin / (64 * P.C)) ∈ Ioc (0:ℝ) P.ε₀ :=
  ⟨lt_min P.range.1 (div_pos N.margin_pos (mul_pos (by norm_num) P.pos)),min_le_left ..⟩

theorem angle_gap (hL : level N ≤ L) :
    8*N.C ≤ (L:ℝ)*N.margin :=
  (div_le_iff₀ N.margin_pos).mp ((le_max_right ..).trans ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr hL)))

theorem width_gap (hL : level N ≤ L) (hΛ : 1 ≤ Λ)
    {i j : N.Label (width hΛ)} (hd : (L:ℝ) * (width hΛ).val < N.separation _ i j) :
    N.C * (width hΛ).val ≤ N.margin * N.separation _ i j / 8 ∧
    N.C * (width hΛ).val ≤ N.margin/4 ∧
    N.C * (width hΛ).val ≤ 1/4 := by
  have h₀ := mul_le_mul_of_nonneg_right (angle_gap hL) (width hΛ).property.1.le
  have h₁ := mul_le_mul_of_nonneg_left hd.le N.margin_pos.le
  have h₂ : N.separation _ i j ≤ 2 := by
    rw [Partitions.separation,Subtype.dist_eq,dist_eq_norm]
    exact (norm_sub_le ..).trans_eq (by simp; norm_num)
  have he := mul_le_mul_of_nonneg_left h₂ N.margin_pos.le
  exact ⟨by linarith only [h₀,h₁],by linarith only [h₀,h₁,he],
    by linarith only [h₀,h₁,he,(margin_mem N).2]⟩

theorem cap_inputs (hB : 2 ≤ B) (hL : level N ≤ L) (hΛ : 1 ≤ Λ)
    {i j : N.Label (width hΛ)} (hd : (L:ℝ) * (width hΛ).val < N.separation _ i j)
    {f : Bounds.D} (hf : f ∈ band Λ B) :
    ∃ (A : Caps) (T : DiagonalCaps.Pair A),
      A.Λ = Λ ∧ A.C₀ = B ∧ A.c = N.C ∧
      T.left.center = i.2.val ∧ T.right.center = j.2.val ∧
      A.c * A.scale ≤ N.margin * T.distance / 8 ∧
      (∃ h : T.left.inputs, T.left.includeInput h = N.piece (width hΛ) i f) ∧
      (∃ h : T.right.inputs, T.right.includeInput h = N.piece (width hΛ) j f) := by
  obtain ⟨ha,_,hb⟩ := width_gap hL hΛ hd
  have hw : (width hΛ).val = (√Λ)⁻¹ := by
    change Λ^(-(1/2:ℝ)) = _
    rw [Real.rpow_neg (zero_le_one.trans hΛ),← Real.sqrt_eq_rpow]
  let A : Caps := ⟨Λ,B,N.C,{i.2.val,j.2.val},hΛ,hB,N.constant,by rwa [← hw]⟩
  let mk := fun (ν : Sphere) (hν : ν ∈ A.centers) =>
    (⟨ν,hν,A.band,measurableSet_Icc,ordConnected_Icc,Subset.rfl⟩ : Side A)
  have hm (k : N.Label (width hΛ)) (hk : k.2.val ∈ A.centers) :
      ∃ h : (mk k.2.val hk).inputs, (mk k.2.val hk).includeInput h = N.piece (width hΛ) k f := by
    have hs := (CapSupply.spectral hB hΛ (E := cap k.2.val (N.C * (width hΛ).val))
      (N.piece (width hΛ) k f).val).mpr ⟨_,rfl,N.piece_band _ hf k,N.piece_cap _ k f⟩
    rw [hw] at hs
    exact ⟨⟨_,hs⟩,rfl⟩
  have hi : i.2.val ∈ A.centers := Set.mem_insert _ _
  have hj : j.2.val ∈ A.centers := Set.mem_insert_of_mem _ (mem_singleton _)
  have hl : 4*N.C ≤ (L:ℝ) := by
    linarith only [angle_gap hL,mul_le_mul_of_nonneg_left (margin_mem N).2
      (Nat.cast_nonneg L),N.constant]
  let T : DiagonalCaps.Pair A :=
    ⟨mk i.2.val hi,mk j.2.val hj,L,hl,by rw [hw] at hd; exact hd.le⟩
  rw [hw] at ha
  exact ⟨A,T,rfl,rfl,rfl,rfl,rfl,ha,hm _ hi,hm _ hj⟩

end Curvature.Initial.FarPacket

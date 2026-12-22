import Curvature.Initial.StructuredSymbol

/-!
# Smooth two-symbol inputs for coefficient rows

The hypotheses common to Definitions `st:fd084-1:rows` and
`st:fd084-1:cap-tests`. The two symbols have the same size
parameters. Neither the lattice count nor any synthesis estimate
is required for forming coefficient rows.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.StructuredSymbol
open Angular (Sphere Space)
open DiagonalCaps (Geometry Caps)

local notation "J" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

structure Pair where
  G : Geometry
  caps : Caps
  pair : DiagonalCaps.Pair caps
  ε : ℝ
  C₁ : ℝ
  Ctr : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  C₁_ge : 1 ≤ C₁
  g2 : G.G2 ε C₁
  g3 : G.G3 ε C₁
  g4 : G.G4 ε C₁
  g5 : G.G5 ε C₁
  g6 : G.G6 Ctr
  p3 : pair.P3 G c₀ c₁ c₂
  b : Symbol G.R₀
  c : Symbol G.R₀
  D : ℝ
  E : ℝ
  size : 1 ≤ D
  nonneg : 0 ≤ E
  S1_b : S1 G b D
  S1_c : S1 G c D
  S3_b : S3 G b E
  S3_c : S3 G c E
  metric_smooth : ContDiff ℝ ∞ G.g
  phase_smooth : ContMDiff J 𝓘(ℝ,ℝ) ∞ G.u
  b_smooth : ContMDiff J 𝓘(ℝ,ℂ) ∞ b.value
  c_smooth : ContMDiff J 𝓘(ℝ,ℂ) ∞ c.value

namespace Pair
variable (P : Pair)

abbrev d := P.pair.distance

theorem d_pos : 0 < P.d := P.pair.distance_pos

theorem d_le : P.d ≤ 2 := by
  rw [d,DiagonalCaps.Pair.distance,Subtype.dist_eq,dist_eq_norm]
  exact (norm_sub_le ..).trans (by rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]; norm_num)

theorem h_pos {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
    (x : Space) : 0 < P.G.h w z x :=
  (mul_pos P.p3.positive.2.1 (sq_pos_of_pos P.d_pos)).trans_le
    (P.p3.bounds x w hw z hz).2.1

theorem pair_U {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) : (P.G.pair w z l₁ l₂ h₁ h₂).U = univ :=
  eq_univ_of_forall fun x => ⟨mem_univ _,P.h_pos hw hz x⟩

end Pair
end Curvature.Initial.StructuredSymbol

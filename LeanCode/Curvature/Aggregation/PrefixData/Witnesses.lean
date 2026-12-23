import Curvature.Aggregation.PrefixData.Choices
import Curvature.Aggregation.Prepared.Tests
import Curvature.Optical.Buffer.Assembly.Main

/-!
# Common angular witnesses for two lists of powers

For `st:fd147-3:parameters`. The numbers of an angular test are witnesses of the angular assembly if
they satisfy the radius margins at `r_*` and if every assembly datum within the thresholds has, at
every aperture up to `c_{*,0}` and every frequency, records with the shear, torsion, symbol,
fixed-time and ray estimates at these numbers. Witnesses for `{-4,…,3}` come from
`st:a19-angular-assembly:main`. The restriction to a shorter list keeps all numbers and estimates.
-/

open Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.Buffer (AngularCap AssemblyChoices AssemblyInput CapChoices PreparedBuffer aperture)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### Monotonicity in the constants -/

section Mono
variable {P : Optical.Buffer.Preparation p} {F : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    {K : AngularCap P F S h η I₀ cs j} {C C' : ℝ} {W W' : ℝ → ℝ}

theorem heat_mono (H : K.HeatEstimates C) (hC : C ≤ C') : K.HeatEstimates C' := fun ν θ hθ v => by
  have h₁ := K.η_pos.le
  have h₂ := Real.rpow_nonneg (K.spectral ν).δ_mem.1.le (1/2)
  exact (H ν θ hθ v).trans (ENNReal.ofReal_le_ofReal (by gcongr))

theorem symbols_mono (H : K.SymbolEstimates C W) (hC : C ≤ C') (hW : ∀ a ∈ F.powers, W a ≤ W' a) :
    K.SymbolEstimates C' W' := by
  have h₀ := K.η_pos.le
  have h₁ : C*η ≤ C'*η := mul_le_mul_of_nonneg_right hC h₀
  have h₂ := ENNReal.ofReal_le_ofReal h₁
  have h₃ {r : ℝ} (hr : r ∈ Ioc 0 (aperture P I₀)) :
      ENNReal.ofReal (C*η*r) ≤ ENNReal.ofReal (C'*η*r) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hr.1.le)
  have h₄ {a : ℝ} (ha : a ∈ F.powers) (q : ℕ) : W a * K.weight q ≤ W' a * K.weight q :=
    mul_le_mul_of_nonneg_right (hW a ha) (K.weight_pos q).le
  exact {
    C_pos := H.C_pos.trans_le hC
    Ca_pos := fun a ha => (H.Ca_pos a ha).trans_le (hW a ha)
    tau_le := fun q hq ν => (H.tau_le q hq ν).trans h₁
    metric_le := fun q hq ν => (H.metric_le q hq ν).trans h₁
    amplitude_le := fun q hq ν => (H.amplitude_le q hq ν).trans h₁
    tau_increment := fun ν r hr θ hθ => (H.tau_increment ν r hr θ hθ).trans (h₃ hr)
    metric_increment := fun ν r hr θ hθ => (H.metric_increment ν r hr θ hθ).trans (h₃ hr)
    amplitude_increment := fun ν r hr θ hθ => (H.amplitude_increment ν r hr θ hθ).trans (h₃ hr)
    chi_increment := fun ν r hr θ hθ => (H.chi_increment ν r hr θ hθ).trans (h₃ hr)
    d_increment_le := fun ν r hr θ hθ => (H.d_increment_le ν r hr θ hθ).trans (h₃ hr)
    second_le := fun θ => (H.second_le θ).trans h₂
    logLapse_le := fun θ => (H.logLapse_le θ).trans h₂
    d_trace := fun ν a v => (H.d_trace ν a v).trans h₂
    b_space := fun θ => (H.b_space θ).trans h₂
    tau_space := fun θ => (H.tau_space θ).trans h₂
    normal_space := fun θ => (H.normal_space θ).trans h₂
    tau_angle := fun θ => (H.tau_angle θ).trans h₂
    b_angle := fun θ => (H.b_angle θ).trans h₂
    weight_le := fun a ha q x hx ν => (H.weight_le a ha q x hx ν).trans (h₄ ha q)
    weight_increment := fun a ha q ν r hr θ hθ => (H.weight_increment a ha q ν r hr θ hθ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h₄ ha q) hr.1.le))
    weight_space := fun a ha q θ => (H.weight_space a ha q θ).trans
      (ENNReal.ofReal_le_ofReal (h₄ ha q))
    weight_angle := fun a ha q θ => (H.weight_angle a ha q θ).trans
      (ENNReal.ofReal_le_ofReal (h₄ ha q))
    amplitude_total := H.amplitude_total.trans h₂ }

end Mono

/-! ### Witnesses -/

/-- The four groups of angular estimates of a record at the numbers of T. -/
structure AngularEstimates (T : AngularTests) {P : Optical.Buffer.Preparation p} {F : CapChoices}
    {S h η I₀ cs : ℝ} {j : ℕ} (K : AngularCap P F S h η I₀ cs j) : Prop where
  shear : K.ShearEstimates T.shear
  heat : K.HeatEstimates T.half
  symbols : K.SymbolEstimates T.sym T.weight
  fixed : K.FixedEstimates T.fixed T.B₀
  rays : K.RayEstimates T.ray T.C₁ T.Kr

/-- The numbers of T are witnesses of the angular assembly for the choices P and the separation
threshold `r_*`. The thresholds are `η_ang = T.η`, `h_* = T.h`, `c_{*,0} = T.c`. The margins are
`c_{*,0} ≤ 1/512` and `192C₁e^{K_ray}c_{*,0} ≤ r_*`. The two buffers are those of `u_-` and of its
antipodal phase. -/
structure IsAngularWitness (P : AssemblyChoices p) {r : ℝ} (hr : 1 ≤ r) (T : AngularTests) :
    Prop where
  thresholds : T.η ≤ 1 ∧ T.h ≤ 1
  margins : T.c ≤ 1/512 ∧ 192 * T.C₁ * Real.exp T.Kr * T.c ≤ r
  order : T.B₀ ≤ T.C₁
  records : ∀ {S h η ε : ℝ} (D : AssemblyInput P S h η ε), h ≤ min T.h (P.Ko*η) → η ≤ T.η →
    T.c ≤ aperture P.toPreparation P.I₀ ∧
    ∀ B : PreparedBuffer P.toPreparation S h η P.I₀,
      B = D.buffer ∨ B = D.buffer.reflectedBuffer → ∀ cs ∈ Ioc 0 T.c, ∀ j : ℕ,
        ∃ K : AngularCap P.toPreparation (T.capChoices hr) S h η P.I₀ cs j,
          K.toPreparedBuffer = B ∧ AngularEstimates T K

/-- Witnesses exist for every finite list which contains `0` and `-1`, every `r_* ≥ 1` and every
upper diameter `d_in ∈ (0,1/4]`. The bounds are enlarged to at least one. -/
theorem exists_angularWitness (P : AssemblyChoices p) {V : Finset ℝ} (h₀ : (0:ℝ) ∈ V)
    (h₁ : (-1:ℝ) ∈ V) {r d : ℝ} (hr : 1 ≤ r) (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    ∃ T : AngularTests, T.powers = V ∧ T.dIn = d ∧ IsAngularWitness P hr T := by
  let F : CapChoices := ⟨V,h₀,h₁,r,hr,d,hd⟩
  obtain ⟨hstar,ηstar,c₀,Cs,Cζ,Cσ,C,B₀,C₁,Kr,Ca,⟨t₁,t₂,t₃⟩,⟨m₁,m₂,-⟩,⟨b₁,b₂,b₃,b₄⟩,H⟩ :=
    Optical.Buffer.angular_assembly P F
  let T : AngularTests := {
    powers := V
    zero_mem := h₀
    neg_one_mem := h₁
    dIn := d
    dIn_mem := hd
    η := ηstar
    η_pos := t₂.1
    h := hstar
    h_pos := t₁.1
    c := c₀
    c_pos := t₃.1
    shear := Cs
    shear_pos := b₁
    half := max 1 Cζ
    one_le_half := le_max_left _ _
    sym := max 1 Cσ
    sym_pos := lt_max_of_lt_left one_pos
    weight := fun a => max 1 (Ca a)
    weight_pos := fun _ _ => lt_max_of_lt_left one_pos
    fixed := max 1 C
    fixed_pos := lt_max_of_lt_left one_pos
    B₀ := B₀
    one_le_B₀ := b₂
    ray := max 1 C
    ray_pos := lt_max_of_lt_left one_pos
    C₁ := C₁
    one_le_C₁ := b₂.trans b₃
    Kr := Kr
    one_le_Kr := b₄ }
  refine ⟨T,rfl,rfl,⟨t₂.2,t₁.2⟩,⟨m₁,m₂⟩,b₃,fun D hh hη => ?_⟩
  obtain ⟨g₁,-,-,g₂⟩ := H D hh hη
  refine ⟨g₁,fun B hB cs hcs j => ?_⟩
  obtain ⟨K,hK,-,k₁,k₂⟩ := g₂ B hB cs hcs j
  exact ⟨K,hK,k₁,heat_mono k₂.heat (le_max_right _ _),
    symbols_mono k₂.symbols (le_max_right _ _) fun _ _ => le_max_right _ _,
    k₂.fixed.enlarge (le_max_right _ _),k₂.rays.enlarge (le_max_right _ _) le_rfl⟩

/-- The same numbers for a shorter list which contains `0` and `-1`. -/
def restrictTests (T : AngularTests) {V : Finset ℝ} (hV : V ⊆ T.powers)
    (h₀ : (0:ℝ) ∈ V) (h₁ : (-1:ℝ) ∈ V) : AngularTests :=
  { T with
    powers := V
    zero_mem := h₀
    neg_one_mem := h₁
    weight_pos := fun a ha => T.weight_pos a (hV ha) }

section Restrict
variable {P : Optical.Buffer.Preparation p} {F F' : CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}

/-- The record with the same buffer, frequency and aperture for another list of powers. -/
def relist (F' : CapChoices) (K : AngularCap P F S h η I₀ cs j) : AngularCap P F' S h η I₀ cs j :=
  ⟨K.toPreparedBuffer,K.η_pos,K.size_le,K.cs_mem⟩

/-- The angular estimates restrict to a shorter list with the same numbers. -/
theorem AngularEstimates.restrict {T : AngularTests} {K : AngularCap P F S h η I₀ cs j}
    (H : AngularEstimates T K) {V : Finset ℝ} (hF : F.powers = T.powers) (hV : V ⊆ T.powers)
    (h₀ : (0:ℝ) ∈ V) (h₁ : (-1:ℝ) ∈ V) (hF' : F'.powers = V) :
    AngularEstimates (restrictTests T hV h₀ h₁) (relist F' K) := by
  have g {a : ℝ} (ha : a ∈ F'.powers) : a ∈ F.powers := hF ▸ hV (hF' ▸ ha)
  exact {
    shear := (AngularCap.shearEstimates_iff (D := K) (D' := relist F' K) rfl _).mp H.shear
    heat := H.heat
    symbols := {
      H.symbols with
      Ca_pos := fun a ha => H.symbols.Ca_pos a (g ha)
      weight_le := fun a ha => H.symbols.weight_le a (g ha)
      weight_increment := fun a ha => H.symbols.weight_increment a (g ha)
      weight_space := fun a ha => H.symbols.weight_space a (g ha)
      weight_angle := fun a ha => H.symbols.weight_angle a (g ha) }
    fixed := ⟨H.fixed.C_pos,H.fixed.one_le_B₀,fun ν f => let B := H.fixed.bounds ν f
      ⟨B.bulk,B.slices,B.one,B.lapse,fun a ha => B.weight a (g ha)⟩⟩
    rays := ⟨H.rays.C_pos,H.rays.one_le_C₁,H.rays.one_le_Kr,fun ν f a ha =>
      H.rays.bounds ν f a (g ha)⟩ }

/-- Witnesses for a list are witnesses for every shorter list which contains `0` and `-1`. -/
theorem IsAngularWitness.restrict {P : AssemblyChoices p} {r : ℝ} {hr : 1 ≤ r} {T : AngularTests}
    (H : IsAngularWitness P hr T) {V : Finset ℝ} (hV : V ⊆ T.powers) (h₀ : (0:ℝ) ∈ V)
    (h₁ : (-1:ℝ) ∈ V) : IsAngularWitness P hr (restrictTests T hV h₀ h₁) where
  thresholds := H.thresholds
  margins := H.margins
  order := H.order
  records D hh hη := ⟨(H.records D hh hη).1,fun B hB cs hcs j => by
    obtain ⟨K,hK,hE⟩ := (H.records D hh hη).2 B hB cs hcs j
    exact ⟨relist _ K,hK,hE.restrict rfl hV h₀ h₁ rfl⟩⟩

end Restrict

end Curvature.Aggregation.PrefixData

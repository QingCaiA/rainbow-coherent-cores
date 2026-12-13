import Rainbow.Paint
import Rainbow.Schedule


open Finset Filter
namespace Rainbow.Nested
open Cuts
variable {V C : Type*} {S Y : Finset V} {c : V → V → C}
  {j : C} {p : V → C} {m k n r : ℕ}

lemma design (hk : 1 ≤ k) (pr : 1 ≤ r) (kr : k ≤ r^5) (rk : r^5 ≤ 32*k)
    (hn : 100*k*r ≤ n) (e : Money k) (he : (∑ i, e i) = edges n) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y j p, Mark c univ Y j p := by
  let N := 4*k*r
  have vu : r^3 ≤ r^4 := Nat.pow_le_pow_right pr (by decide)
  have uk : r^4 ≤ 32*k := (Nat.pow_le_pow_right pr (show 4 ≤ 5 by decide)).trans rk
  have nk : k ≤ k*r := Nat.le_mul_of_pos_right _ pr
  let x := n-(r^4+4*N)
  have fit : r^4+5*N ≤ n := by unfold N;linarith
  have ex : n = r^4 + (x+N+N+N+N) := by unfold x; omega
  have nx : N ≤ x := by unfold x;omega
  have cost : toll (r^4) (r^3) ≤ r^7 := by
    unfold toll
    linarith only [twice (r^3),congrArg (r^3*·) (Nat.sub_add_cancel vu),
      Nat.zero_le (r^3),Nat.zero_le (r^6)]
  have pay : k*toll (r^4) (r^3) < ∑ i, e i := by
    have p : 0 < k*r := by positivity
    have m1 : 2*k ≤ n := by linarith
    have big : 100*(k*r) ≤ n := by linarith only [hn]
    have sq := Nat.mul_le_mul big big
    have l : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    linarith only [he,twice n,l,sq,Nat.mul_le_mul_left k cost,
      Nat.mul_le_mul_left (k*r^2) rk,Nat.mul_pos p p]
  obtain ⟨j,hj⟩ := afford pay
  have fitj : toll (r^4) (r^3) ≤ e j := by omega
  have split : edges n = Cuts.edges (r^4-r^3)+bill (r^4) (x+N+N+N+N)+toll (r^4) (r^3) := by
    have hu := cross (r^3) (r^4-r^3)
    rw [Nat.add_sub_of_le vu] at hu
    rw [ex,cross,hu,bill,toll]
    ring
  have pl := schedule hk pr kr (N:=N) le_rfl nx (spend e j (toll (r^4) (r^3))) (by have := spent fitj;omega)
  obtain ⟨c,Y,p,sc,m,h,_⟩ := paint j vu pl (univ : Finset (Fin n)) (by simpa using ex)
  exact ⟨c,⟨sc,fun i => by rw [m,refund fitj]⟩,Y,j,p,h⟩
end Rainbow.Nested

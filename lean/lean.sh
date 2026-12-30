set -eu
export LEAN_PATH=.
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version | tee version.log
grep -Fq 'version 4.31.0,' version.log
lean -o ATCascade.olean ATCascade.lean >base.log
lean -o Short.olean Short.lean >short.log
lean Second.lean >second.log
cat short.log second.log
for t in short89 short337 short1361 prefixes1361 Split.forget other1361 exchange; do
    grep -Fq "'ATCascade.$t' does not depend on any axioms" short.log second.log
done
for t in lower89 lower337; do
    grep -Fq "'ATCascade.$t' depends on axioms: [propext, Quot.sound]" short.log
done
if grep -Fq sorryAx base.log short.log second.log; then exit 1; fi
sed 's/23 \* (65 \* (524801/23 * (66 * (524801/' Short.lean > Wrong.lean
if lean Wrong.lean > wrong.log 2>&1; then exit 1; fi
grep -Fq 'Application type mismatch' wrong.log
grep -Fq 'IsAT 66' wrong.log
echo 'PASS Lean witnesses, lower bounds and negative control'
